module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkMeasure
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FoldedFieldsAtEmpty

@[expose] public section

/-!
# The walk measure's second component, free of ARL-wrapped reservations (round 47)

`reports/bc3-w3-r46.md` §1: an ARL wrap (`Value.RaiseWrap.leafArl`) of a live reservation keeps
both `Value.openMbCount` (an ARL counts its content) and `Value.rlTrueCount` (the RL is kept).
`Value.rlFreeCount` does not count the live reservation an ARL holds through its holder chain
(round 48, `reports/bc3-inv-p3darl.md` PA-9: fix T's holders `Value.HoldsLiveResW`, shared and
fake mutable loans and conditionals over an `RL(true)`): an ARL wrap of a holder lowers it by one
and keeps `openMbCount`; a de-reservation lowers it by one; ⊥ and VML wraps and header raises
keep it. A write is additive for it when the written node keeps its holder bit, or when it lies
along a loan spine (which never enters an ARL): `Write.rlFreeCount_add`. Proof-only.
-/

namespace BorrowCheck.LLBCA

/-- Proof-only (fix T of `reports/bc3-w2-r47.md`, local copy until w2's `Value.HoldsLiveRes` is
    merged): **`v` holds a live reservation** — it is one, or a shared loan, fake mutable loan or
    conditional over a holder. -/
def Value.HoldsLiveResW : Value → Prop
  | .resLoan true .. => True
  | .shrLoan _ _ _ m => Value.HoldsLiveResW m
  | .fakeMutLoan _ m => Value.HoldsLiveResW m
  | .ifThenElse _ _ m _ _ => Value.HoldsLiveResW m
  | _ => False

/-- `1` at a holder of a live reservation (`Value.HoldsLiveResW`), `0` elsewhere. -/
def Value.holdBit : Value → Nat
  | .resLoan true .. => 1
  | .shrLoan _ _ _ m => m.holdBit
  | .fakeMutLoan _ m => m.holdBit
  | .ifThenElse _ _ m _ _ => m.holdBit
  | _ => 0

mutual
/-- The number of live reservations `RL(true)` of a value, but for the one an activated reserved
    loan holds through its holder chain (`Value.holdBit`, round 48). -/
def Value.rlFreeCount : Value → Nat
  | .resLoan true _ _ _ _ v _ _ _ _ _ => v.rlFreeCount + 1
  | .resLoan false _ _ _ _ v _ _ _ _ _ => v.rlFreeCount
  | .activatedResLoan _ _ _ _ _ v => v.rlFreeCount - v.holdBit
  | .mutBorrow _ _ _ _ _ v | .ifThenElse _ _ v _ _ | .var _ v | .pinnedMutBorrow _ _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v
  | .shrLoan _ _ _ v | .activatedResBorrow _ _ _ _ v
  | .cyclicResLoan _ _ _ _ _ _ _ v | .box v | .bot (some v) _
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) => v.rlFreeCount
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => Values.rlFreeCount vs
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .bot none _
  | .fnPtr .. => 0

def Values.rlFreeCount : List Value → Nat
  | [] => 0
  | v :: vs => v.rlFreeCount + Values.rlFreeCount vs
end

/-- A holder counts the live reservation it holds. -/
theorem Value.holdBit_le (v : Value) : v.holdBit ≤ v.rlFreeCount := by
  induction h : sizeOf v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  subst h
  cases v with
  | resLoan res =>
      cases res with
      | true => simp [Value.holdBit, Value.rlFreeCount]
      | false => simp [Value.holdBit]
  | shrLoan vis ℓ α m =>
      have := ih (sizeOf m) (by simp; omega) m rfl
      simpa [Value.holdBit, Value.rlFreeCount] using this
  | fakeMutLoan α m =>
      have := ih (sizeOf m) (by simp; omega) m rfl
      simpa [Value.holdBit, Value.rlFreeCount] using this
  | ifThenElse s b m t0 t =>
      have := ih (sizeOf m) (by simp; omega) m rfl
      simpa [Value.holdBit, Value.rlFreeCount] using this
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box
  | adt | variants | bot | fnPtr => simp [Value.holdBit]

/-- The bit of a holder. -/
theorem Value.holdBit_of_holds_aux : ∀ v : Value, v.HoldsLiveResW → v.holdBit = 1 := by
  intro v
  induction h' : sizeOf v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  intro h
  subst h'
  cases v with
  | resLoan res =>
      cases res with
      | true => rfl
      | false => exact h.elim
  | shrLoan vis ℓ α m => exact ih (sizeOf m) (by simp; omega) m rfl h
  | fakeMutLoan α m => exact ih (sizeOf m) (by simp; omega) m rfl h
  | ifThenElse s b m t0 t => exact ih (sizeOf m) (by simp; omega) m rfl h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box
  | adt | variants | bot | fnPtr => exact h.elim

theorem Value.holdBit_of_holds {v : Value} (h : v.HoldsLiveResW) : v.holdBit = 1 :=
  Value.holdBit_of_holds_aux v h

/-- A live reservation is a holder. -/
theorem Value.HoldsLiveResW.of_isLiveRes {v : Value} (h : v.IsLiveRes) : v.HoldsLiveResW := by
  cases v with
  | resLoan res =>
      cases res with
      | true => trivial
      | false => exact h.elim
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box
  | adt | variants | bot | fnPtr | ifThenElse => exact h.elim

theorem Values.rlFreeCount_set :
    ∀ {vs : List Value} {i : Nat} {x y : Value}, vs[i]? = some y →
      Values.rlFreeCount (vs.set i x) + y.rlFreeCount = Values.rlFreeCount vs + x.rlFreeCount
  | [], _, _, _, h => by simp at h
  | v :: vs, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.rlFreeCount]
      omega
  | v :: vs, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := Values.rlFreeCount_set (x := x) h
      simp only [List.set_cons_succ, Values.rlFreeCount]
      omega

/-- **A write keeps every holder bit above it** when it keeps the written node's. -/
theorem Write.holdBit_eq {c c' x : Value} {P : PathElems} (hw : Write c P x c') :
    ∀ {old : Value}, Read c P old → old.holdBit = x.holdBit → c'.holdBit = c.holdBit := by
  induction hw with
  | base hP hout =>
      intro old hr h
      subst hP hout
      cases Read.det hr (.base rfl rfl)
      exact h.symm
  | shrLoan hv hP hout _ ih =>
      intro old hr h
      subst hv hP hout
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hd
      subst hd
      simpa [Value.holdBit] using ih hrd h
  | fakeMutLoan hv hP hout _ ih =>
      intro old hr h
      subst hv hP hout
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hd
      subst hd
      simpa [Value.holdBit] using ih hrd h
  | ifThenElse hv hP hout _ ih =>
      intro old hr h
      subst hv hP hout
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hd
      subst hd
      simpa [Value.holdBit] using ih hrd h
  | @resLoan v₀ v_n out₀ v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ_f τs projs Pi hv hP hout _ _ =>
      intro _ _ _
      subst hv hout
      cases res with
      | true => rfl
      | false => rfl
  | _ => intros; subst_vars; rfl

/-- A write at the root replaces the value. -/
theorem Write.nil_eq_rf {v nv v' : Value} (hw : Write v [] nv v') : v' = nv := by
  cases hw with
  | base _ h => exact h
  | _ => contradiction

/-- The side condition of an additive write, passed to a child. -/
theorem Write.rfOk_child {v c nv : Value} {e : PathElem} {P : PathElems}
    (hc : v.childAt e = some c)
    (hok : (∀ old, Read v (e :: P) old → old.holdBit = nv.holdBit) ∨
      v.LoanSpineAlong false (e :: P)) :
    (∀ old, Read c P old → old.holdBit = nv.holdBit) ∨ c.LoanSpineAlong false P :=
  hok.imp (fun h o hro => h o (Read.cons_iff.mpr ⟨c, hc, hro⟩)) (fun hs => (hs.child hc).1)

/-- **A write replaces the count of the overwritten node by that of the new one**, when the new
    node keeps the old one's holder bit (so every holder bit above it is kept, `Write.holdBit_eq`)
    or the write is along a loan spine (which never enters an ARL). -/
theorem Write.rlFreeCount_add {v nv v' : Value} {P : PathElems} (hw : Write v P nv v') :
    ((∀ old, Read v P old → old.holdBit = nv.holdBit) ∨ v.LoanSpineAlong false P) →
    ∀ {old : Value}, Read v P old →
      v'.rlFreeCount + old.rlFreeCount = v.rlFreeCount + nv.rlFreeCount := by
  induction hw with
  | base hP hout =>
      intro _ old hr
      subst hP hout
      cases Read.det hr (.base rfl rfl)
      omega
  | var hv hP hout _ ih =>
      intro hok old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hok' := Write.rfOk_child hc hok
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hok' hrc
      simp only [Value.rlFreeCount]
      omega
  | derefBox hv hP hout _ ih =>
      intro hok old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hok' := Write.rfOk_child hc hok
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hok' hrc
      simp only [Value.rlFreeCount]
      omega
  | derefMutBorrow hv hP hout _ ih =>
      intro hok old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hok' := Write.rfOk_child hc hok
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hok' hrc
      simp only [Value.rlFreeCount]
      omega
  | cyclicMutBorrow hv hP hout _ ih =>
      intro hok old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hok' := Write.rfOk_child hc hok
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hok' hrc
      simp only [Value.rlFreeCount]
      omega
  | pinnedMutBorrow hv hP hout _ ih =>
      intro hok old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hok' := Write.rfOk_child hc hok
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hok' hrc
      simp only [Value.rlFreeCount]
      omega
  | virtualMutLoan hv hP hout _ ih =>
      intro hok old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hok' := Write.rfOk_child hc hok
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hok' hrc
      simp only [Value.rlFreeCount]
      omega
  | fakeMutLoan hv hP hout _ ih =>
      intro hok old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hok' := Write.rfOk_child hc hok
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hok' hrc
      simp only [Value.rlFreeCount]
      omega
  | bot hv hP hout _ ih | deadMutBorrow hv hP hout _ ih | deadShrBorrow hv hP hout _ ih =>
      intro hok old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hok' := Write.rfOk_child hc hok
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hok' hrc
      simp only [Value.rlFreeCount]
      omega
  | shrLoan hv hP hout _ ih =>
      intro hok old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hok' := Write.rfOk_child hc hok
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hok' hrc
      simp only [Value.rlFreeCount]
      omega
  | activatedResBorrow hv hP hout _ ih =>
      intro hok old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hok' := Write.rfOk_child hc hok
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hok' hrc
      simp only [Value.rlFreeCount]
      omega
  | @resLoan v₀ v_n out₀ v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ_f τs projs Pi hv hP hout _ ih =>
      intro hok old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hok' := Write.rfOk_child hc hok
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hok' hrc
      cases res with
      | true =>
          simp only [Value.rlFreeCount]
          omega
      | false =>
          simp only [Value.rlFreeCount]
          omega
  | @activatedResLoan v₀ v_n out₀ v_l v'_l α β τ_p τ_c τ_f projs Pi hv hP hout hw' ih =>
      intro hok old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hok' := Write.rfOk_child hc hok
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have h1 := ih hok' hrc
      have hb₁ := Value.holdBit_le v_l
      have hb₂ := Value.holdBit_le v'_l
      have hbit : v'_l.holdBit = v_l.holdBit := by
        rcases hok with h | hs
        · exact Write.holdBit_eq hw' hrc (h old hr)
        · simp [Value.LoanSpineAlong] at hs
      simp only [Value.rlFreeCount]
      omega
  | cyclicResLoan hv hP hout _ ih =>
      intro hok old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hok' := Write.rfOk_child hc hok
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hok' hrc
      simp only [Value.rlFreeCount]
      omega
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      intro hok old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hok' := Write.rfOk_child hc hok
      simp only [Value.childAt] at hc
      rw [hi] at hc
      cases hc
      have := ih hok' hrc
      have hs := Values.rlFreeCount_set (x := v_i') hi
      simp only [Value.rlFreeCount]
      omega
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout _ ih =>
      intro hok old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hok' := Write.rfOk_child hc hok
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hok' hrc
      have hs := Values.rlFreeCount_set (x := υ') hf
      simp only [Value.rlFreeCount]
      omega
  | @fieldVariants v₀ v_n out₀ υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      intro hok old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hok' := Write.rfOk_child hc hok
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hok' hrc
      have hs := Values.rlFreeCount_set (x := υ') hf
      simp only [Value.rlFreeCount]
      omega
  | ifThenElse hv hP hout _ ih =>
      intro hok old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hok' := Write.rfOk_child hc hok
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hok' hrc
      simp only [Value.rlFreeCount]
      omega

/-- The live reservations of an environment that are not an ARL's direct content. -/
def Env.rlFreeCount (Ω : Env) : Nat :=
  (Ω.bindings.map fun q => q.2.rlFreeCount).sum

private theorem sum_map_set_rf {f : BC.Binder × Value → Nat} :
    ∀ {l : List (BC.Binder × Value)} {i : Nat} {x y : BC.Binder × Value}, l[i]? = some y →
      ((l.set i x).map f).sum + f y = (l.map f).sum + f x
  | [], _, _, _, h => by simp at h
  | a :: l, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
  | a :: l, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := sum_map_set_rf (f := f) (x := x) h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

/-- **The environment's count across the update of a binding.** -/
theorem Env.rlFreeCount_update {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    (hget : Ω.bindings[i]? = some (b, root)) :
    (Ω.update i out).rlFreeCount + root.rlFreeCount = Ω.rlFreeCount + out.rlFreeCount := by
  have hs : ((Ω.bindings.set i (b, out)).map fun q => q.2.rlFreeCount).sum + root.rlFreeCount =
      (Ω.bindings.map fun q => q.2.rlFreeCount).sum + out.rlFreeCount :=
    sum_map_set_rf (f := fun q : BC.Binder × Value => q.2.rlFreeCount) hget
  unfold Env.rlFreeCount
  rw [Env.bindings_update Ω i out hget]
  omega

end BorrowCheck.LLBCA

end
