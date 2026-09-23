/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand.BorrowDepOp — preservation of the counted
  borrow-dependency invariant `Env.BorrowDepAcyclic` across operand evaluation.

  The invariant maintained here is the *counted* one: cyclic mutable pairs make
  outright acyclicity of the borrow-dependency graph unattainable, so what is
  preserved is that every cycle crosses a dereference.

  Only `Op-Move` has real content: its `⊥`-write both removes a subtree from the
  environment and relocates the moved value to a fresh anonymous binding.
  `Op-Literal` leaves the environment alone and pushes a literal, `Op-Copy`
  leaves it alone and pushes a copy (and `Copy` never produces a mutable or
  cyclic mutable borrow), and `Op-Tuple`/`Op-Cons` fold an operand stack.

  **Counting.**  Every map below sends a direct edge of the post-state to a
  direct edge of the pre-state whose *inner* path `P` is literally the same
  list, so `PathElems.derefCount P` — and hence the edge's count — is unchanged.
  No case decreases a count, which is what `Env.BorrowDepAcyclic.of_direct_origin`
  needs.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowDep
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.TupleWf
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.ConsWf

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### Shape inversion for the two edge recognisers -/

private theorem Value.toMutOrCyclicBorrow_eq_some_iff {v v_c : Value} {ℓ : LoanId} :
    v.toMutOrCyclicBorrow = some (ℓ, v_c) ↔
      (∃ α₀ α τ_p, v = .mutBorrow ℓ α₀ α τ_p v_c) ∨
      (∃ β τ_p τ_c, v = .cyclicMutBorrow ℓ β τ_p τ_c v_c) := by
  cases v with
  | lit => simp [Value.toMutOrCyclicBorrow]
  | var => simp [Value.toMutOrCyclicBorrow]
  | tuple => simp [Value.toMutOrCyclicBorrow]
  | mutLoan => simp [Value.toMutOrCyclicBorrow]
  | mutBorrow => simp [Value.toMutOrCyclicBorrow, eq_comm]
  | deadMutBorrow => simp [Value.toMutOrCyclicBorrow]
  | cyclicMutLoan => simp [Value.toMutOrCyclicBorrow]
  | cyclicMutBorrow => simp [Value.toMutOrCyclicBorrow, eq_comm]
  | virtualMutLoan => simp [Value.toMutOrCyclicBorrow]
  | fakeMutLoan => simp [Value.toMutOrCyclicBorrow]
  | shrLoan => simp [Value.toMutOrCyclicBorrow]
  | shrBorrow => simp [Value.toMutOrCyclicBorrow]
  | deadShrBorrow => simp [Value.toMutOrCyclicBorrow]
  | box => simp [Value.toMutOrCyclicBorrow]
  | adt => simp [Value.toMutOrCyclicBorrow]
  | bot => simp [Value.toMutOrCyclicBorrow]

private theorem Value.toMutOrCyclicLoan_eq_some_iff {v : Value} {ℓ : LoanId} :
    v.toMutOrCyclicLoan = some ℓ ↔
      (∃ vis α₀ α τ_f τs, v = .mutLoan vis ℓ α₀ α τ_f τs) ∨
      (∃ vis α τ_f τs, v = .cyclicMutLoan vis ℓ α τ_f τs) := by
  cases v with
  | lit => simp [Value.toMutOrCyclicLoan]
  | var => simp [Value.toMutOrCyclicLoan]
  | tuple => simp [Value.toMutOrCyclicLoan]
  | mutLoan => simp [Value.toMutOrCyclicLoan, eq_comm]
  | mutBorrow => simp [Value.toMutOrCyclicLoan]
  | deadMutBorrow => simp [Value.toMutOrCyclicLoan]
  | cyclicMutLoan => simp [Value.toMutOrCyclicLoan, eq_comm]
  | cyclicMutBorrow => simp [Value.toMutOrCyclicLoan]
  | virtualMutLoan => simp [Value.toMutOrCyclicLoan]
  | fakeMutLoan => simp [Value.toMutOrCyclicLoan]
  | shrLoan => simp [Value.toMutOrCyclicLoan]
  | shrBorrow => simp [Value.toMutOrCyclicLoan]
  | deadShrBorrow => simp [Value.toMutOrCyclicLoan]
  | box => simp [Value.toMutOrCyclicLoan]
  | adt => simp [Value.toMutOrCyclicLoan]
  | bot => simp [Value.toMutOrCyclicLoan]

/-! ### Values that can never be the source of a dependency edge -/

/-- No mutable or cyclic mutable borrow is reachable inside `v`. A value with
    this property contributes no `DirectBorrowDep` *source* when it is pushed on
    the environment. -/
def Value.NoMutOrCyclicBorrow (v : Value) : Prop :=
  ∀ {Q : PathElems} {w w_c : Value} {ℓ : LoanId},
    Read v Q w → w.toMutOrCyclicBorrow ≠ some (ℓ, w_c)

theorem Value.NoMutOrCyclicBorrow.lit {lv : Literal} :
    (Value.lit lv).NoMutOrCyclicBorrow := by
  intro Q w w_c ℓ hread
  cases hread with
  | base hQ hw =>
      subst hw
      simp [Value.toMutOrCyclicBorrow]
  | _ => simp only [reduceCtorEq] at *

/-- `Copy` builds only literals, type-variable wrappers, shared borrows and
    tuples, so its result contains no mutable borrow and — since there is no
    `Copy` rule producing one — no cyclic mutable borrow either. -/
theorem Copy.noMutOrCyclicBorrow {Δ : TyVarCtx} {Γ : LftCtx} {v out : Value}
    (hcopy : Copy D Δ Γ v out) : out.NoMutOrCyclicBorrow := by
  induction hcopy with
  | lit hv hout =>
      subst hv
      subst hout
      intro Q w w_c ℓ hread
      cases hread with
      | base hQ hw =>
          subst hw
          simp [Value.toMutOrCyclicBorrow]
      | _ => simp only [reduceCtorEq] at *
  | var hv hout _ hinner ih =>
      subst hv
      subst hout
      intro Q w w_c ℓ hread
      cases hread with
      | var hvalue hP hreadInner =>
          injection hvalue with _ hv_inner
          subst hv_inner
          exact ih hreadInner
      | base hQ hw =>
          subst hw
          simp [Value.toMutOrCyclicBorrow]
      | _ => simp only [reduceCtorEq] at *
  | shrBorrow hv hout _ _ =>
      subst hv
      subst hout
      intro Q w w_c ℓ hread
      cases hread with
      | base hQ hw =>
          subst hw
          simp [Value.toMutOrCyclicBorrow]
      | _ => simp only [reduceCtorEq] at *
  | tuple hv hout hlen hcomponents ih =>
      subst hv
      subst hout
      intro Q w w_c ℓ hread
      cases hread with
      | fieldTuple hvalue hlookup hP hinner =>
          injection hvalue with hvs
          subst hvs
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          rw [← hget] at hinner
          exact ih _ (by omega) hinner
      | base hQ hw =>
          subst hw
          simp [Value.toMutOrCyclicBorrow]
      | _ => simp only [reduceCtorEq] at *
  | shrLoan hv _ ih => exact ih
  | virtualMutLoanSkip hv _ ih => exact ih
  | fakeMutLoanSkip hv _ ih => exact ih
  | deadMutBorrowSkip hv _ ih => exact ih
  | deadShrBorrowSkip hv _ ih => exact ih
  | botSkip hv _ ih => exact ih

/-! ### Structural transports of the invariant -/

/-- Pushing a value with no reachable mutable or cyclic mutable borrow adds no
    dependency edge: every edge of the extended environment reads its source at a
    position `≥ 1`, hence at the very same value, along the very same inner
    path. -/
theorem Env.BorrowDepAcyclic.consAnon_noMutOrCyclicBorrow {Ω : Env} {v : Value}
    (hacyc : Ω.BorrowDepAcyclic) (hnv : v.NoMutOrCyclicBorrow) :
    (Env.consAnon v Ω).BorrowDepAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' n hdep
  cases hdep with
  | @borrow π P v_b v_p v' v'_c houter hborrow hinner htarget hn =>
      subst hn
      obtain ⟨pos, projs⟩ := π
      cases pos with
      | zero =>
          rw [consAnon_envRead_zero] at houter
          exact absurd hborrow (hnv houter)
      | succ i =>
          rw [consAnon_envRead_succ] at houter
          exact BorrowDep.borrow houter hborrow hinner htarget
  | @loan π P v_b v_p v_l houter hborrow hinner hloan hn =>
      subst hn
      obtain ⟨pos, projs⟩ := π
      cases pos with
      | zero =>
          rw [consAnon_envRead_zero] at houter
          exact absurd hborrow (hnv houter)
      | succ i =>
          rw [consAnon_envRead_succ] at houter
          exact BorrowDep.loan houter hborrow hinner hloan

/-- Dropping the head anonymous binding cannot create a dependency: every edge of
    the tail is an edge of the whole, at the same count. -/
private theorem Env.BorrowDepAcyclic.tail_consAnon {Ω : Env} {v : Value}
    (hacyc : (Env.consAnon v Ω).BorrowDepAcyclic) : Ω.BorrowDepAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' n hdep
  cases hdep with
  | @borrow π P v_b v_p v' v'_c houter hborrow hinner htarget hn =>
      subst hn
      obtain ⟨pos, projs⟩ := π
      exact BorrowDep.borrow
        ((consAnon_envRead_succ (v := v) (Ω := Ω)).mpr houter)
        hborrow hinner htarget
  | @loan π P v_b v_p v_l houter hborrow hinner hloan hn =>
      subst hn
      obtain ⟨pos, projs⟩ := π
      exact BorrowDep.loan
        ((consAnon_envRead_succ (v := v) (Ω := Ω)).mpr houter)
        hborrow hinner hloan

theorem Env.BorrowDepAcyclic.tail_consAnonList {Ω : Env} :
    ∀ {held : List Value},
      (Env.consAnonList held Ω).BorrowDepAcyclic → Ω.BorrowDepAcyclic := by
  intro held
  induction held with
  | nil => exact fun h => h
  | cons w held ih =>
      intro h
      exact ih (Env.BorrowDepAcyclic.tail_consAnon h)

/-- Folding the operand stack into a tuple preserves the invariant: reading the
    folded environment at any path reads exactly the same value as reading the
    stack at the corresponding path. -/
theorem Env.BorrowDepAcyclic.tuple_of_stack {Ω : Env} {vs : List Value}
    (hacyc : (Env.consAnonList vs.reverse Ω).BorrowDepAcyclic) :
    (Env.consAnon (.tuple vs) Ω).BorrowDepAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' n hdep
  cases hdep with
  | @borrow π P v_b v_p v' v'_c houter hborrow hinner htarget hn =>
      subst hn
      obtain ⟨π₀, _, houter'⟩ :=
        envRead_tuple_to_stack' houter
          (by rintro rfl; simp [Value.toMutOrCyclicBorrow] at hborrow)
      exact BorrowDep.borrow houter' hborrow hinner htarget
  | @loan π P v_b v_p v_l houter hborrow hinner hloan hn =>
      subst hn
      obtain ⟨π₀, _, houter'⟩ :=
        envRead_tuple_to_stack' houter
          (by rintro rfl; simp [Value.toMutOrCyclicBorrow] at hborrow)
      exact BorrowDep.loan houter' hborrow hinner hloan

/-- The `Op-Cons` analogue of `Env.BorrowDepAcyclic.tuple_of_stack`. -/
theorem Env.BorrowDepAcyclic.cons_of_stack {Ω : Env} {T : String} {n : Nat}
    {αs : Option (List (Option Lifetime))} {τargs : List BC.Value} {vs : List Value}
    (hacyc : (Env.consAnonList vs.reverse Ω).BorrowDepAcyclic) :
    (Env.consAnon (.adt T n true αs τargs vs) Ω).BorrowDepAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' m hdep
  cases hdep with
  | @borrow π P v_b v_p v' v'_c houter hborrow hinner htarget hn =>
      subst hn
      obtain ⟨π₀, _, houter'⟩ :=
        envRead_cons_to_stack' houter
          (by rintro rfl; simp [Value.toMutOrCyclicBorrow] at hborrow)
      exact BorrowDep.borrow houter' hborrow hinner htarget
  | @loan π P v_b v_p v_l houter hborrow hinner hloan hn =>
      subst hn
      obtain ⟨π₀, _, houter'⟩ :=
        envRead_cons_to_stack' houter
          (by rintro rfl; simp [Value.toMutOrCyclicBorrow] at hborrow)
      exact BorrowDep.loan houter' hborrow hinner hloan

/-! ### `Op-Move`: the `⊥`-write and the relocation of the moved value -/

/-- If two source paths relocate to `target` and to `target ++ suffix`, the
    second is the first extended by the same suffix. Recovered verbatim from the
    pre-`4c4a1d5` `Proofs/Sim/Assign/Acyclic.lean`. -/
private theorem Relocated.source_append {i : Nat} {Pi suffix : PathElems}
    {source target source' : Path}
    (h₀ : Relocated i Pi source target)
    (h₁ : Relocated i Pi source' (target ++ suffix)) :
    source' = source ++ suffix := by
  obtain ⟨p, P⟩ := source
  obtain ⟨p', P'⟩ := source'
  rcases h₀ with rfl | ⟨rfl, Q, rfl, rfl⟩
  case inl =>
    rcases h₁ with hshift | ⟨hpos, Q', hprojs, hzero⟩
    · injection hshift with hpos hprojs
      change p + 1 = p' + 1 at hpos
      have hp : p = p' := by omega
      subst p'
      change P ++ suffix = P' at hprojs
      cases hprojs
      rfl
    · have hposZero := congrArg Path.pos hzero
      simp at hposZero
  case inr =>
    rcases h₁ with hshift | ⟨hpos, Q', hprojs, hzero⟩
    · have hposShift := congrArg Path.pos hshift
      simp at hposShift
    · injection hzero with hpos' hprojs'
      change Q ++ suffix = Q' at hprojs'
      subst Q'
      apply congrArg₂ Path.mk
      · exact hpos
      · simpa [List.append_assoc] using hprojs

/-- The shared half of `Env.BorrowDepAcyclic.move_relocate` for an edge whose
    source is an *ordinary* mutable borrow.

    The `⊥`-write may have removed part of the borrow's pointee, so relocating
    the source read alone loses the inner read. Relocating the *combined* path
    `π ++ (deref :: P)` instead, and splitting it again at the relocated source,
    recovers an inner read along the very same `P` — which is what keeps the
    edge's count `PathElems.derefCount P` unchanged. -/
private theorem move_reloc_deref_edge {Ω : Env} {v old out : Value} {i : Nat}
    {Pi : PathElems} {τ_v : BC.Value}
    (hlook : Ω.lookup i = some old)
    (hreadV : MutRead old Pi v)
    (hwriteValue : Write old Pi (.bot none τ_v) out)
    {π π₁ : Path} {P : PathElems} {v_p r : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value}
    (houter : EnvRead (Env.consAnon v (Ω.update i out)) π
      (.mutBorrow ℓ α₀ α τ_p v_p))
    (hrel₁ : Relocated i Pi π₁ (π ++ (PathElem.deref :: P)))
    (hsrc₁ : EnvRead Ω π₁ r) :
    ∃ (π₀ : Path) (v_p₀ : Value),
      EnvRead Ω π₀ (.mutBorrow ℓ α₀ α τ_p v_p₀) ∧ Read v_p₀ P r := by
  obtain ⟨π₀, v_p₀, hrel₀, houter₀⟩ :=
    reloc_in_mutBorrow hlook hreadV hwriteValue houter
  have hπ₁ : π₁ = π₀ ++ (PathElem.deref :: P) :=
    hrel₀.source_append hrel₁
  subst hπ₁
  obtain ⟨mid, hprefix, hrest⟩ := hsrc₁.split
  have hmid := EnvRead.det hprefix houter₀
  subst hmid
  cases hrest with
  | derefMutBorrow hv hP hinner₀ =>
      injection hv with _ _ _ _ hvp
      subst hvp
      injection hP with _ hPeq
      subst hPeq
      exact ⟨π₀, v_p₀, houter₀, hinner₀⟩
  | base hP hr => simp at hP
  | var hv _ _ => simp at hv
  | derefBox hv _ _ => simp at hv
  | deadMutBorrow hv _ _ => simp at hv
  | deadShrBorrow hv _ _ => simp at hv
  | cyclicMutBorrow hv _ _ => simp at hv
  | virtualMutLoan hv _ _ => simp at hv
  | fakeMutLoan hv _ _ => simp at hv
  | bot hv _ _ => simp at hv
  | shrLoan hv _ _ => simp at hv
  | fieldTuple hv _ _ _ => simp at hv
  | fieldAdt hv _ _ _ => simp at hv

/-- **`Op-Move` preserves the counted invariant.**

    The moved value `v` is relocated to a fresh anonymous binding and the place
    it came from is overwritten with `⊥` (with *no* retained value, so the
    subtree simply disappears). Every direct edge of the resulting environment
    maps back to a direct edge of `Ω` **at the same count**: the inner path `P`
    of the edge is carried across the relocation unchanged. -/
theorem Env.BorrowDepAcyclic.move_relocate {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v : Value} {i : Nat} {Pi : PathElems} {τ_v : BC.Value}
    (hacyc : Ω.BorrowDepAcyclic)
    (hpl : Place Γ Ω p .mut v ⟨i, Pi⟩)
    (hnc : PathElem.cycle ∉ Pi)
    (hwrite : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) Ω') :
    (Env.consAnon v Ω').BorrowDepAcyclic := by
  cases hpl with
  | base hfind hlook hpe =>
      rcases place_mut_read hpe rfl with ⟨Pi₀, hpath, hreadV⟩ | hcyc
      case inr => exact absurd hcyc hnc
      simp only [Path.mk.injEq, List.nil_append] at hpath
      obtain ⟨rfl, rfl⟩ := hpath
      cases hwrite with
      | @base oldValue out hlook' hwriteValue hΩ =>
          change Ω.lookup i = some oldValue at hlook'
          obtain rfl : oldValue = _ :=
            Option.some.inj (hlook'.symm.trans hlook)
          subst hΩ
          apply hacyc.of_direct_origin
          intro ℓ ℓ' n hdep
          cases hdep with
          | @borrow π P v_b v_p w w_c houter hborrow hinner htarget hn =>
              subst hn
              rcases Value.toMutOrCyclicBorrow_eq_some_iff.mp hborrow with
                ⟨α₀, α, τ_p, rfl⟩ | ⟨β, τ_p, τ_c, rfl⟩
              · have hcomb :
                    EnvRead (Env.consAnon v (Ω.update i out))
                      (π ++ (PathElem.deref :: P)) w := by
                  obtain ⟨pos, projs⟩ := π
                  exact houter.append (Read.derefMutBorrow rfl rfl hinner)
                rcases Value.toMutOrCyclicBorrow_eq_some_iff.mp htarget with
                  ⟨γ₀, γ, σ_p, rfl⟩ | ⟨γ, σ_p, σ_c, rfl⟩
                · obtain ⟨π₁, w'_c, hrel₁, hsrc₁⟩ :=
                    reloc_in_mutBorrow hlook hreadV hwriteValue hcomb
                  obtain ⟨π₀, v_p₀, houter₀, hinner₀⟩ :=
                    move_reloc_deref_edge hlook hreadV hwriteValue houter
                      hrel₁ hsrc₁
                  exact BorrowDep.borrow houter₀ rfl hinner₀ rfl
                · obtain ⟨π₁, hrel₁, hsrc₁⟩ :=
                    reloc_in_simple hlook hreadV hwriteValue
                      ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
                      hcomb
                  obtain ⟨π₀, v_p₀, houter₀, hinner₀⟩ :=
                    move_reloc_deref_edge hlook hreadV hwriteValue houter
                      hrel₁ hsrc₁
                  exact BorrowDep.borrow houter₀ rfl hinner₀ rfl
              · obtain ⟨π₀, hrel₀, houter₀⟩ :=
                  reloc_in_simple hlook hreadV hwriteValue
                    ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
                    houter
                exact BorrowDep.borrow houter₀ rfl hinner htarget
          | @loan π P v_b v_p w houter hborrow hinner hloan hn =>
              subst hn
              rcases Value.toMutOrCyclicBorrow_eq_some_iff.mp hborrow with
                ⟨α₀, α, τ_p, rfl⟩ | ⟨β, τ_p, τ_c, rfl⟩
              · have hcomb :
                    EnvRead (Env.consAnon v (Ω.update i out))
                      (π ++ (PathElem.deref :: P)) w := by
                  obtain ⟨pos, projs⟩ := π
                  exact houter.append (Read.derefMutBorrow rfl rfl hinner)
                rcases Value.toMutOrCyclicLoan_eq_some_iff.mp hloan with
                  ⟨vis, γ₀, γ, σ_f, σs, rfl⟩ | ⟨vis, γ, σ_f, σs, rfl⟩
                · obtain ⟨π₁, hrel₁, hsrc₁⟩ :=
                    reloc_in_simple hlook hreadV hwriteValue
                      ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
                      hcomb
                  obtain ⟨π₀, v_p₀, houter₀, hinner₀⟩ :=
                    move_reloc_deref_edge hlook hreadV hwriteValue houter
                      hrel₁ hsrc₁
                  exact BorrowDep.loan houter₀ rfl hinner₀ rfl
                · obtain ⟨π₁, hrel₁, hsrc₁⟩ :=
                    reloc_in_simple hlook hreadV hwriteValue
                      ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
                      hcomb
                  obtain ⟨π₀, v_p₀, houter₀, hinner₀⟩ :=
                    move_reloc_deref_edge hlook hreadV hwriteValue houter
                      hrel₁ hsrc₁
                  exact BorrowDep.loan houter₀ rfl hinner₀ rfl
              · obtain ⟨π₀, hrel₀, houter₀⟩ :=
                  reloc_in_simple hlook hreadV hwriteValue
                    ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
                    houter
                exact BorrowDep.loan houter₀ rfl hinner hloan

end BorrowCheck.LLBCA

end
