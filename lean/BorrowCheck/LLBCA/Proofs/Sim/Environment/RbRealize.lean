module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbCallReadyDefs
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRCCore627
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRoundTrip

@[expose] public section

/-! # Realization pass for reserved-borrow call-entry readiness (`Env.RbCallReady`)

Proof-only. Establishes `Env.RbCallReady Ω'` from `Env.SimInvariant D Δ Γ [] Ω` via
`RC608.rc_step (A := fun _ => False)` on the lexicographic measure `(Ω.rlTrueCount, Ω.openRbCount)`,
and proves that `Env.RealStepClass_m75D` preserves `Env.RbCallReady` so `callRealizeA11_m394B` can
run immediately after `Env.SimInvariant.rbRealize`.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Part 1: Count of open reserved borrows (`Value.openRbCount`) -/

mutual
/-- The number of reserved borrows `RB(…)` of a value that lie neither below a `⊥`/dead borrow
    nor below a virtual mutable loan (enters `.resLoan _` for both `true` and `false` so
    `Subtype.resLoan` keeps the count non-increasing). -/
def Value.openRbCount : Value → Nat
  | .resBorrow .. => 1
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ _ | .cyclicMutLoan ..
  | .shrBorrow .. | .deadShrBorrow _ _ _ _ | .cyclicResBorrow ..
  | .bot _ _ | .fnPtr .. | .virtualMutLoan .. => 0
  | .mutBorrow _ _ _ _ _ v
  | .ifThenElse _ _ v _ _ | .var _ v | .pinnedMutBorrow _ _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResLoan _ _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v => v.openRbCount
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => Values.openRbCount vs

def Values.openRbCount : List Value → Nat
  | [] => 0
  | v :: vs => v.openRbCount + Values.openRbCount vs
end

/-- The number of open reserved borrows of an environment. -/
def Env.openRbCount (Ω : Env) : Nat :=
  (Ω.bindings.map fun q => q.2.openRbCount).sum

theorem Values.openRbCount_le_of_mem :
    ∀ {vs : List Value} {i : Nat} {c : Value}, vs[i]? = some c →
      c.openRbCount ≤ Values.openRbCount vs
  | [], _, _, h => by simp at h
  | v :: vs, 0, c, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [Values.openRbCount]
      omega
  | v :: vs, i + 1, c, h => by
      simp only [List.getElem?_cons_succ] at h
      have := Values.openRbCount_le_of_mem h
      simp only [Values.openRbCount]
      omega

theorem Values.openRbCount_le_of_getElem :
    ∀ {vs vs' : List Value}, vs.length = vs'.length →
      (∀ i (hi : i < vs.length) (hi' : i < vs'.length),
        (vs'[i]'hi').openRbCount ≤ (vs[i]'hi).openRbCount) →
      Values.openRbCount vs' ≤ Values.openRbCount vs
  | [], [], _, _ => Nat.le_refl _
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | v :: vs, v' :: vs', hlen, hpoint => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hhead := hpoint 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at hhead
      have htail := Values.openRbCount_le_of_getElem hlen fun i hi hi' => by
        have h := hpoint (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi')
        simpa only [List.getElem_cons_succ] using h
      simp only [Values.openRbCount]
      omega

theorem Values.openRbCount_lt_of_getElem :
    ∀ {vs vs' : List Value}, vs.length = vs'.length →
      (∀ i (hi : i < vs.length) (hi' : i < vs'.length),
        (vs'[i]'hi').openRbCount ≤ (vs[i]'hi).openRbCount) →
      ∀ (k : Nat) (hk : k < vs.length) (hk' : k < vs'.length),
      (vs'[k]'hk').openRbCount < (vs[k]'hk).openRbCount →
      Values.openRbCount vs' < Values.openRbCount vs
  | [], [], _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | [], _ :: _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _, _ => by simp at hlen
  | v :: vs, v' :: vs', hlen, hpoint, 0, _, _, hlt => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.getElem_cons_zero] at hlt
      have htail := Values.openRbCount_le_of_getElem hlen fun i hi hi' => by
        have h := hpoint (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi')
        simpa only [List.getElem_cons_succ] using h
      simp only [Values.openRbCount]
      omega
  | v :: vs, v' :: vs', hlen, hpoint, k + 1, hk, hk', hlt => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hhead := hpoint 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at hhead
      simp only [List.getElem_cons_succ] at hlt
      have htail := Values.openRbCount_lt_of_getElem hlen (fun i hi hi' => by
          have h := hpoint (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi')
          simpa only [List.getElem_cons_succ] using h)
        k (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hk') hlt
      simp only [Values.openRbCount]
      omega

theorem Values.openRbCount_set :
    ∀ {vs : List Value} {i : Nat} {x y : Value}, vs[i]? = some y →
      Values.openRbCount (vs.set i x) + y.openRbCount = Values.openRbCount vs + x.openRbCount
  | [], _, _, _, h => by simp at h
  | v :: vs, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.openRbCount]
      omega
  | v :: vs, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := Values.openRbCount_set (x := x) h
      simp only [List.set_cons_succ, Values.openRbCount]
      omega

theorem Write.openRbCount_add {w w' nv old : Value} {P : PathElems} (hw : Write w P nv w')
    (hr : Read w P old) (hbot : PathElem.bot ∉ P) (hvml : w.NoVmlAlong P) :
    w'.openRbCount + old.openRbCount = w.openRbCount + nv.openRbCount := by
  induction hw with
  | base hP hout =>
      subst hP hout
      have h := hr.det (.base rfl rfl)
      subst h
      omega
  | bot _ hP _ _ _ | deadMutBorrow _ hP _ _ _ | deadShrBorrow _ hP _ _ _ =>
      subst hP
      exact absurd (List.mem_cons_self ..) hbot
  | virtualMutLoan hv hP _ _ _ =>
      subst hv hP
      exact hvml.not_vml.elim
  | var hv hP hout hinner ih | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih | pinnedMutBorrow hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih | fakeMutLoan hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih | activatedResBorrow hv hP hout hinner ih
  | resLoan hv hP hout hinner ih | activatedResLoan hv hP hout hinner ih
  | cyclicResLoan hv hP hout hinner ih | ifThenElse hv hP hout hinner ih =>
      subst hv hP hout
      have h := ih (hr.after_child rfl) (fun hm => hbot (List.mem_cons_of_mem _ hm))
        (hvml.tail rfl)
      simp only [Value.openRbCount]
      omega
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv hlookup hP hout hinner ih =>
      subst hv hP hout
      have h := ih (hr.after_child hlookup) (fun hm => hbot (List.mem_cons_of_mem _ hm))
        (hvml.tail hlookup)
      have hs := Values.openRbCount_set (x := v_i') hlookup
      simp only [Value.openRbCount]
      omega
  | @fieldAdt v v_n out υ_f υ' T n cons αs τs υs ηs ζ φ f projs Pi hv hlookup hP hout hinner ih =>
      subst hv hP hout
      have h := ih (hr.after_child hlookup) (fun hm => hbot (List.mem_cons_of_mem _ hm))
        (hvml.tail hlookup)
      have hs := Values.openRbCount_set (x := υ') hlookup
      simp only [Value.openRbCount]
      omega
  | @fieldVariants v v_n out υ_f υ' T n τs υs V f projs Pi hv hlookup hP hout hinner ih =>
      subst hv hP hout
      have h := ih (hr.after_child hlookup) (fun hm => hbot (List.mem_cons_of_mem _ hm))
        (hvml.tail hlookup)
      have hs := Values.openRbCount_set (x := υ') hlookup
      simp only [Value.openRbCount]
      omega

private theorem sum_map_set_rb {f : BC.Binder × Value → Nat} :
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
      have ih := sum_map_set_rb (f := f) (x := x) h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

theorem openRbCount_update_add {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    (hget : Ω.bindings[i]? = some (b, root)) :
    (Ω.update i out).openRbCount + root.openRbCount = Ω.openRbCount + out.openRbCount := by
  unfold Env.openRbCount
  rw [Env.bindings_update Ω i out hget]
  exact sum_map_set_rb (f := fun q => q.2.openRbCount) hget

theorem openRbCount_pos {H : Lifetime → Prop} :
    ∀ {P : PathElems} {v : Value} {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p : BC.Ty}
      {τs : List BC.Ty} {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f : BC.Ty},
    Read v P (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) → v.PinW H P → 0 < v.openRbCount
  | [], v, _, _, _, _, _, _, _, _, _, _, hr, _ => by
      cases Read.det hr (.base rfl rfl)
      simp [Value.openRbCount]
  | e :: R, v, res, ℓ, α₀, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hp => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      obtain ⟨hnb, hpc⟩ := PinOriginW.pinW_cons.mp hp
      have hpos := openRbCount_pos hrc (hpc _ hc)
      cases v with
      | mutBorrow | ifThenElse | var | pinnedMutBorrow | cyclicMutBorrow
      | fakeMutLoan | shrLoan | activatedResLoan | resLoan
      | activatedResBorrow | cyclicResLoan | box =>
          obtain ⟨rfl, -⟩ := RC608.childAt_sole rfl hc
          simpa [Value.openRbCount] using hpos
      | tuple vs | adt _ _ _ _ _ vs _ _ _ | variants _ _ _ vs _ =>
          cases e with
          | field k =>
              simp only [Value.childAt] at hc
              have hle := Values.openRbCount_le_of_mem hc
              simp only [Value.openRbCount]
              omega
          | _ => simp [Value.childAt] at hc
      | bot | deadMutBorrow | deadShrBorrow | virtualMutLoan =>
          exact absurd ⟨by simp [Value.PinBlocks], rfl⟩ hnb
      | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-! ### Part 2: Forward tracking of reserved borrows across `Subtype` (`Subtype.fwd_rb`) -/

/-- Forward tracking of weakly pinnable reserved borrows across an LLBCα subtyping. -/
def FwdRb (Γ : BC.LftCtx) (H : Lifetime → Prop) (v v' : Value) : Prop :=
  ∀ (P : PathElems) (res : Bool) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty)
    (β₀ : Lifetime) (β : Option Lifetime) (τ_f_0 τ_f : BC.Ty),
    Read v P (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) →
    v.PinW H P → PathElem.var ∉ P →
    v'.openRbCount < v.openRbCount ∨
      ∃ (P' : PathElems) (res' : Bool) (α' : Lifetime) (τs' : List BC.Ty) (β' : Option Lifetime)
        (τ'_f : BC.Ty),
        Read v' P' (.resBorrow res' ℓ α₀ α' τ_p τs' β₀ β' τ_f_0 τ'_f) ∧
        v'.PinW H P' ∧ PathElem.var ∉ P' ∧
        BC.LftLe Γ (some α) (some α') ∧
        (∀ r, v'.RLOn P' r → v.RLOn P r)

private theorem fwdRb_refl {Γ : BC.LftCtx} {H : Lifetime → Prop} (v : Value) : FwdRb Γ H v v :=
  fun P res _ _ α _ τs _ β _ τ_f hr hp hv =>
    .inr ⟨P, res, α, τs, β, τ_f, hr, hp, hv, .reflOld rfl, fun _ h => h⟩

private theorem fwdRb_trans {Γ : BC.LftCtx} {H : Lifetime → Prop} {v₀ v₁ v₂ : Value}
    (h₁ : FwdRb Γ H v₀ v₁) (h₂ : FwdRb Γ H v₁ v₂)
    (hc₁ : v₁.openRbCount ≤ v₀.openRbCount) (hc₂ : v₂.openRbCount ≤ v₁.openRbCount) :
    FwdRb Γ H v₀ v₂ := by
  intro P res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hr hp hv
  rcases h₁ P res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hr hp hv with hlt |
    ⟨P₁, res₁, α₁, τs₁, β₁, τ_f₁, hr₁, hp₁, hv₁, hle₁, hrl₁⟩
  · exact .inl (by omega)
  · rcases h₂ P₁ res₁ ℓ α₀ α₁ τ_p τs₁ β₀ β₁ τ_f_0 τ_f₁ hr₁ hp₁ hv₁ with hlt |
      ⟨P₂, res₂, α₂, τs₂, β₂, τ_f₂, hr₂, hp₂, hv₂, hle₂, hrl₂⟩
    · exact .inl (by omega)
    · exact .inr ⟨P₂, res₂, α₂, τs₂, β₂, τ_f₂, hr₂, hp₂, hv₂, .trans hle₁ hle₂,
        fun r h => hrl₁ r (hrl₂ r h)⟩

private theorem fwdRb_node {Γ : BC.LftCtx} {H : Lifetime → Prop} {v v' c c' : Value}
    {e : PathElem} (hs : v.soleChild = some c) (hs' : v'.soleChild = some c')
    (he : RC608.soleEdge v = some e) (he' : RC608.soleEdge v' = some e)
    (hne : e ≠ .var)
    (hnrb : ∀ res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f,
      v ≠ .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)
    (hblk : ¬ v.PinBlocksW H → ¬ v'.PinBlocksW H)
    (hrl : ∀ r, v'.resLoanId = some r → v.resLoanId = some r)
    (hcnt : c'.openRbCount < c.openRbCount → v'.openRbCount < v.openRbCount)
    (ih : FwdRb Γ H c c') : FwdRb Γ H v v' := by
  have hc : v.childAt e = some c := RC608.childAt_of_sole hs he
  have hc' : v'.childAt e = some c' := RC608.childAt_of_sole hs' he'
  intro P res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hr hp hv
  cases P with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hnrb _ _ _ _ _ _ _ _ _ _)
  | cons e₀ R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, he₀⟩ := RC608.childAt_sole hs hd
      obtain rfl : e = e₀ := Option.some.inj (he.symm.trans he₀)
      obtain ⟨hnb, hpc⟩ := PinOriginW.pinW_cons.mp hp
      rcases ih R res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hrd (hpc _ hd)
          (fun h => hv (List.mem_cons_of_mem _ h)) with hlt |
        ⟨P', res', α', τs', β', τ_f', hr', hp', hv', hle', hrl'⟩
      · exact .inl (hcnt hlt)
      · refine .inr ⟨e :: P', res', α', τs', β', τ_f', Read.cons_iff.mpr ⟨c', hc', hr'⟩,
          PinOriginW.pinW_cons.mpr ⟨hblk hnb, fun c₀ hc₀ => ?_⟩, ?_, hle', fun r h => ?_⟩
        · rw [hc'] at hc₀
          cases hc₀
          exact hp'
        · intro hmem
          rcases List.mem_cons.mp hmem with h | h
          · exact hne h.symm
          · exact hv' h
        · rcases PinOriginW.rlOn_cons.mp h with h | ⟨c₀, hc₀, h⟩
          · exact PinOriginW.rlOn_cons.mpr (.inl (hrl r h))
          · rw [hc'] at hc₀
            cases hc₀
            exact PinOriginW.rlOn_cons.mpr (.inr ⟨d, hc, hrl' r h⟩)

private theorem fwdRb_unwrap {Γ : BC.LftCtx} {H : Lifetime → Prop} {v c v' : Value}
    (hs : v.soleChild = some c)
    (hnrb : ∀ res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f,
      v ≠ .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)
    (hcv : v.openRbCount = c.openRbCount) (ih : FwdRb Γ H c v') : FwdRb Γ H v v' := by
  intro P res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hr hp hv
  cases P with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hnrb _ _ _ _ _ _ _ _ _ _)
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, -⟩ := RC608.childAt_sole hs hd
      obtain ⟨-, hpc⟩ := PinOriginW.pinW_cons.mp hp
      rcases ih R res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hrd (hpc _ hd)
          (fun h => hv (List.mem_cons_of_mem _ h)) with hlt |
        ⟨P', res', α', τs', β', τ_f', hr', hp', hv', hle', hrl'⟩
      · exact .inl (hcv ▸ hlt)
      · exact .inr ⟨P', res', α', τs', β', τ_f', hr', hp', hv', hle',
          fun r h => PinOriginW.rlOn_cons.mpr (.inr ⟨d, hd, hrl' r h⟩)⟩

private theorem fwdRb_wrap {Γ : BC.LftCtx} {H : Lifetime → Prop} {v v' c' : Value}
    {e : PathElem} (hs' : v'.soleChild = some c') (he' : RC608.soleEdge v' = some e)
    (hne : e ≠ .var) (hnb : ¬ v'.PinBlocksW H) (hrl' : v'.resLoanId = none)
    (hcv' : v'.openRbCount = c'.openRbCount) (ih : FwdRb Γ H v c') : FwdRb Γ H v v' := by
  have hc' : v'.childAt e = some c' := RC608.childAt_of_sole hs' he'
  intro P res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hr hp hv
  rcases ih P res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hr hp hv with hlt |
    ⟨P', res', α', τs', β', τ_f', hr', hp', hv', hle', hrl⟩
  · exact .inl (hcv' ▸ hlt)
  · refine .inr ⟨e :: P', res', α', τs', β', τ_f', Read.cons_iff.mpr ⟨c', hc', hr'⟩,
      PinOriginW.pinW_cons.mpr ⟨hnb, fun c₀ hc₀ => ?_⟩, ?_, hle', fun r h => ?_⟩
    · rw [hc'] at hc₀
      cases hc₀
      exact hp'
    · intro hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact hne h.symm
      · exact hv' h
    · rcases PinOriginW.rlOn_cons.mp h with h | ⟨c₀, hc₀, h⟩
      · rw [hrl'] at h
        cases h
      · rw [hc'] at hc₀
        cases hc₀
        exact hrl r h

private theorem fwdRb_block {Γ : BC.LftCtx} {H : Lifetime → Prop} {v v' : Value}
    (h0 : v'.openRbCount = 0) : FwdRb Γ H v v' := by
  intro P res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hr hp _
  have := openRbCount_pos hr hp
  exact .inl (by omega)

private theorem fwdRb_vacuous {Γ : BC.LftCtx} {H : Lifetime → Prop} {v v' : Value}
    (hnrb : ∀ res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f,
      v ≠ .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)
    (hb : v.PinBlocksW H ∨ ∀ e, v.childAt e = none) : FwdRb Γ H v v' := by
  intro P res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hr hp _
  exfalso
  cases P with
  | nil => exact hnrb _ _ _ _ _ _ _ _ _ _ (Read.det hr (.base rfl rfl)).symm
  | cons e R =>
      rcases hb with hb | hb
      · exact (PinOriginW.pinW_cons.mp hp).1 hb
      · obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hr
        rw [hb e] at hd
        cases hd

private theorem fwdRb_fields {Γ : BC.LftCtx} {H : Lifetime → Prop} {v v' : Value}
    {vs vs' : List Value}
    (hc : ∀ e d, v.childAt e = some d → ∃ k, e = .field k ∧ vs[k]? = some d)
    (hc' : ∀ k, v'.childAt (.field k) = vs'[k]?)
    (hnrb : ∀ res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f,
      v ≠ .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)
    (hlen : vs.length = vs'.length)
    (hcv : v.openRbCount = Values.openRbCount vs)
    (hcv' : v'.openRbCount = Values.openRbCount vs')
    (hle : ∀ k (hk : k < vs.length) (hk' : k < vs'.length),
      (vs'[k]'hk').openRbCount ≤ (vs[k]'hk).openRbCount)
    (ih : ∀ k (hk : k < vs.length) (hk' : k < vs'.length), FwdRb Γ H (vs[k]'hk) (vs'[k]'hk'))
    (hblk : ¬ v.PinBlocksW H → ¬ v'.PinBlocksW H) (hrl : v'.resLoanId = none) :
    FwdRb Γ H v v' := by
  intro P res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hr hp hv
  cases P with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hnrb _ _ _ _ _ _ _ _ _ _)
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      obtain ⟨k, rfl, hkd⟩ := hc _ d hd
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hkd
      have hk' : k < vs'.length := hlen ▸ hk
      obtain ⟨hnb, hpc⟩ := PinOriginW.pinW_cons.mp hp
      have hd' : v'.childAt (.field k) = some vs'[k] := by
        rw [hc', List.getElem?_eq_getElem hk']
      rcases ih k hk hk' R res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hrd (hpc _ hd)
          (fun h => hv (List.mem_cons_of_mem _ h)) with hlt |
        ⟨P', res', α', τs', β', τ_f', hr', hp', hv', hle', hrl'⟩
      · exact .inl (by
          rw [hcv, hcv']
          exact Values.openRbCount_lt_of_getElem hlen hle k hk hk' hlt)
      · refine .inr ⟨.field k :: P', res', α', τs', β', τ_f', Read.cons_iff.mpr ⟨_, hd', hr'⟩,
          PinOriginW.pinW_cons.mpr ⟨hblk hnb, fun c₀ hc₀ => ?_⟩, ?_, hle', fun r h => ?_⟩
        · rw [hd'] at hc₀
          cases hc₀
          exact hp'
        · simp only [List.mem_cons, reduceCtorEq, false_or]
          exact hv'
        · rcases PinOriginW.rlOn_cons.mp h with h | ⟨c₀, hc₀, h⟩
          · rw [hrl] at h
            cases h
          · rw [hd'] at hc₀
            cases hc₀
            exact PinOriginW.rlOn_cons.mpr (.inr ⟨_, hd, hrl' r h⟩)

local macro "rb_nb_simp" : tactic =>
  `(tactic| simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo,
    Value.resLoanId])

/-- **Forward tracking of reserved borrows across an LLBCα subtyping**: under `v.VmlLive Γ`,
    `Value.openRbCount` never increases, and every weakly pinnable reserved borrow either drops
    out of `openRbCount` or survives with `LftLe Γ (some α) (some α')` and the same `ℓ, α₀, β₀`. -/
theorem Subtype.fwd_rb {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value} (H : Lifetime → Prop) (h : Subtype D Δ Γ Α Λ v v') :
    v.VmlLive Γ → v'.openRbCount ≤ v.openRbCount ∧ FwdRb Γ H v v' := by
  induction h with
  | refl he =>
      subst he
      exact fun _ => ⟨Nat.le_refl _, fwdRb_refl _⟩
  | transRule h₁ _ ih₁ ih₂ =>
      intro hvl
      obtain ⟨hc₁, hf₁⟩ := ih₁ hvl
      obtain ⟨hc₂, hf₂⟩ := ih₂ (Subtype.pinOriginW H h₁ hvl).1
      exact ⟨Nat.le_trans hc₂ hc₁, fwdRb_trans hf₁ hf₂ hc₁ hc₂⟩
  | resBorrow hv hv' hle _ _ _ _ _ =>
      subst hv hv'
      refine fun _ => ⟨Nat.le_refl _, fun P res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hr _ _ => ?_⟩
      cases P with
      | nil =>
          have he := Read.det hr (.base rfl rfl)
          cases he
          exact .inr ⟨[], _, _, _, _, _, .base rfl rfl, MbOrigin.pinW_nil, List.not_mem_nil, hle,
            fun _ h => absurd h PinOriginW.rlOn_nil⟩
      | cons e P =>
          obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | literalValue hv hv' | shrBorrow hv hv' | mutLoan hv hv' | cyclicMutLoan hv hv'
  | cyclicResBorrow hv hv' | fnPtr hv hv' | botBotEmpty hv hv' | symbolicElim hv hv'
  | symbolicSubtype hv hv' =>
      subst hv hv'
      exact fun _ => ⟨by simp only [Value.openRbCount, le_refl],
        fwdRb_vacuous (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (.inr (Value.childAt_of_isLeaf rfl))⟩
  | mutBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .deref) rfl)
      exact ⟨by simpa only [Value.openRbCount] using hc,
        fwdRb_node rfl rfl rfl rfl (by simp) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ => by rb_nb_simp) (fun r h => by simp [Value.resLoanId] at h)
          (fun h => by simpa only [Value.openRbCount] using h) hf⟩
  | fakeMutLoan hv hv' _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨by simpa only [Value.openRbCount] using hc,
        fwdRb_node rfl rfl rfl rfl (by simp) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ => by rb_nb_simp) (fun r h => by simp [Value.resLoanId] at h)
          (fun h => by simpa only [Value.openRbCount] using h) hf⟩
  | shrLoan hv hv' _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨by simpa only [Value.openRbCount] using hc,
        fwdRb_node rfl rfl rfl rfl (by simp) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ => by rb_nb_simp) (fun r h => by simp [Value.resLoanId] at h)
          (fun h => by simpa only [Value.openRbCount] using h) hf⟩
  | activatedResBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨by simpa only [Value.openRbCount] using hc,
        fwdRb_node rfl rfl rfl rfl (by simp) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ => by rb_nb_simp) (fun r h => by simp [Value.resLoanId] at h)
          (fun h => by simpa only [Value.openRbCount] using h) hf⟩
  | resLoan hv hv' _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨by simpa only [Value.openRbCount] using hc,
        fwdRb_node rfl rfl rfl rfl (by simp) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ => by rb_nb_simp) (fun r h => h)
          (fun h => by simpa only [Value.openRbCount] using h) hf⟩
  | activatedResLoan hv hv' _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨by simpa only [Value.openRbCount] using hc,
        fwdRb_node rfl rfl rfl rfl (by simp) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ => by rb_nb_simp) (fun r h => by simp [Value.resLoanId] at h)
          (fun h => by simpa only [Value.openRbCount] using h) hf⟩
  | box hv hv' _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .deref) rfl)
      exact ⟨by simpa only [Value.openRbCount] using hc,
        fwdRb_node rfl rfl rfl rfl (by simp) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ => by rb_nb_simp) (fun r h => by simp [Value.resLoanId] at h)
          (fun h => by simpa only [Value.openRbCount] using h) hf⟩
  | ifThenElse hv hv' _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .ifThenElse) rfl)
      exact ⟨by simpa only [Value.openRbCount] using hc,
        fwdRb_node rfl rfl rfl rfl (by simp) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ => by rb_nb_simp) (fun r h => by simp [Value.resLoanId] at h)
          (fun h => by simpa only [Value.openRbCount] using h) hf⟩
  | cyclicMutBorrow hv hv' | pinnedMutBorrow hv hv' | cyclicResLoan hv hv'
  | virtualMutLoan hv hv' | deadMutBorrow hv hv' | deadShrBorrow hv hv'
  | botBotValue hv hv' | deadMutBorrowValue hv hv' | deadShrBorrowValue hv hv' =>
      subst hv hv'
      exact fun _ => ⟨by simp only [Value.openRbCount, le_refl],
        fwdRb_vacuous (fun _ _ _ _ _ _ _ _ _ _ h => by cases h) (.inl (by rb_nb_simp))⟩
  | @virtualMutLoanDeadLeft _ _ _ _ _ _ _ _ _ _ hv hdead =>
      subst hv
      intro hvl
      exfalso
      have hα := hvl [] _ _ _ _ _ (.base rfl rfl)
      cases hdead with
      | dead hdeq hn => cases hdeq; exact hn hα
      | emptyDead hdeq => cases hdeq
  | fakeMutLoanDeadLeft hv _ _ ih | shrLoanDeadLeft hv _ _ ih =>
      subst hv
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨by simpa only [Value.openRbCount] using hc,
        fwdRb_unwrap rfl (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (by simp only [Value.openRbCount]) hf⟩
  | activatedResBorrowLeft hv _ _ _ ih =>
      subst hv
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨by simpa only [Value.openRbCount] using hc,
        fwdRb_unwrap rfl (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (by simp only [Value.openRbCount]) hf⟩
  | activatedResLoanLeft hv _ _ _ _ ih =>
      subst hv
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨by simpa only [Value.openRbCount] using hc,
        fwdRb_unwrap rfl (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (by simp only [Value.openRbCount]) hf⟩
  | activatedResBorrowRight hv' _ =>
      subst hv'
      exact fun _ => ⟨by simp only [Value.openRbCount, le_refl],
        fwdRb_wrap rfl rfl (by simp) (by rb_nb_simp) rfl (by simp only [Value.openRbCount])
          (fwdRb_refl _)⟩
  | activatedResLoanRight hv' _ _ _ _ =>
      subst hv'
      exact fun _ => ⟨by simp only [Value.openRbCount, le_refl],
        fwdRb_wrap rfl rfl (by simp) (by rb_nb_simp) rfl (by simp only [Value.openRbCount])
          (fwdRb_refl _)⟩
  | fakeMutLoanRight hv hv' _ ih | shrLoanRight hv hv' _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih hvl
      exact ⟨by simpa only [Value.openRbCount] using hc,
        fwdRb_wrap rfl rfl (by simp) (by rb_nb_simp) rfl (by simp only [Value.openRbCount]) hf⟩
  | virtualMutLoanRight hv hv' =>
      subst hv hv'
      exact fun _ => ⟨by simp only [Value.openRbCount]; omega,
        fwdRb_block (by simp only [Value.openRbCount])⟩
  | bot hv hv' =>
      subst hv hv'
      exact fun _ => ⟨by simp only [Value.openRbCount]; omega,
        fwdRb_block (by simp only [Value.openRbCount])⟩
  | mutBorrowDeadRight hv' | shrBorrowDeadRight hv' =>
      subst hv'
      exact fun _ => ⟨by simp only [Value.openRbCount]; omega,
        fwdRb_block (by simp only [Value.openRbCount])⟩
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro hvl
      have hk : ∀ k (hk : k < _), _ := fun k hk => ih k hk (VmlLive.child hvl
        (E := .field k) (by simp [Value.childAt, hk]))
      refine ⟨by
          simp only [Value.openRbCount]
          exact Values.openRbCount_le_of_getElem hlen (fun k hk' _ => (hk k hk').1),
        fwdRb_fields (fun e d h => ?_) (fun _ => rfl)
          (fun _ _ _ _ _ _ _ _ _ _ h => by cases h) hlen
          (by simp only [Value.openRbCount]) (by simp only [Value.openRbCount])
          (fun k hk' _ => (hk k hk').1) (fun k hk' _ => (hk k hk').2)
          (fun _ => by rb_nb_simp) rfl⟩
      cases e with
      | field k => exact ⟨k, rfl, h⟩
      | _ => simp [Value.childAt] at h
  | adt hv hv' _ _ _ _ _ _ _ _ _ hlen _ _ ih =>
      subst hv hv'
      intro hvl
      have hk : ∀ k (hk : k < _), _ := fun k hk => ih k hk (VmlLive.child hvl
        (E := .field k) (by simp [Value.childAt, hk]))
      refine ⟨by
          simp only [Value.openRbCount]
          exact Values.openRbCount_le_of_getElem hlen (fun k hk' _ => (hk k hk').1),
        fwdRb_fields (fun e d h => ?_) (fun _ => rfl)
          (fun _ _ _ _ _ _ _ _ _ _ h => by cases h) hlen
          (by simp only [Value.openRbCount]) (by simp only [Value.openRbCount])
          (fun k hk' _ => (hk k hk').1) (fun k hk' _ => (hk k hk').2)
          (fun h => by simpa [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo,
            Value.resLoanId] using h) rfl⟩
      cases e with
      | field k => exact ⟨k, rfl, h⟩
      | _ => simp [Value.childAt] at h
  | variants hv hv' _ _ _ _ _ _ _ _ _ _ _ _ _ hlen _ ih
  | consVariants hv hv' _ _ _ _ hlen _ ih
  | variantsCons hv hv' _ _ _ hlen _ ih
  | variantsAdt hv hv' _ _ hlen _ _ _ _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      have hk : ∀ k (hk : k < _), _ := fun k hk => ih k hk (VmlLive.child hvl
        (E := .field k) (by simp [Value.childAt, hk]))
      refine ⟨by
          simp only [Value.openRbCount]
          exact Values.openRbCount_le_of_getElem hlen (fun k hk' _ => (hk k hk').1),
        fwdRb_fields (fun e d h => ?_) (fun _ => rfl)
          (fun _ _ _ _ _ _ _ _ _ _ h => by cases h) hlen
          (by simp only [Value.openRbCount]) (by simp only [Value.openRbCount])
          (fun k hk' _ => (hk k hk').1) (fun k hk' _ => (hk k hk').2)
          (fun _ => by rb_nb_simp) rfl⟩
      cases e with
      | field k => exact ⟨k, rfl, h⟩
      | _ => simp [Value.childAt] at h

/-! ### Part 3: Anchor-list preservation & lifetime-isolation helpers -/

private theorem flatMap_set_eq {A B : Type} (f : A → List B) :
    ∀ {l : List A} {i : Nat} {x y : A}, l[i]? = some y → f x = f y →
      (l.set i x).flatMap f = l.flatMap f
  | [], _, _, _, h, _ => by simp at h
  | a :: l, 0, x, y, h, hfx => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [hfx]
  | a :: l, i + 1, x, y, h, hfx => by
      simp only [List.getElem?_cons_succ] at h
      simp [flatMap_set_eq f h hfx]

private theorem values_anchorList_set :
    ∀ {vs : List Value} {i : Nat} {x y : Value}, vs[i]? = some y →
      x.anchorList = y.anchorList →
      (Values.folds (vs.set i x)).flatMap foldAnchors = (Values.folds vs).flatMap foldAnchors
  | [], _, _, _, h, _ => by simp at h
  | v :: vs, 0, x, y, h, hxy => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.folds, List.flatMap_append]
      exact congrArg (· ++ (Values.folds vs).flatMap foldAnchors) hxy
  | v :: vs, i + 1, x, y, h, hxy => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, Values.folds, List.flatMap_append]
      exact congrArg (v.anchorList ++ ·) (values_anchorList_set h hxy)

private theorem Write.anchorList_eq {w w' nv old : Value} {P : PathElems}
    (hw : Write w P nv w') (hr : Read w P old) (heq : nv.anchorList = old.anchorList) :
    w'.anchorList = w.anchorList := by
  induction hw with
  | base hP hout =>
      subst hP hout
      cases Read.det hr (.base rfl rfl)
      exact heq
  | var hv hP hout _ ih | derefBox hv hP hout _ ih | derefMutBorrow hv hP hout _ ih
  | pinnedMutBorrow hv hP hout _ ih | cyclicMutBorrow hv hP hout _ ih
  | virtualMutLoan hv hP hout _ ih | fakeMutLoan hv hP hout _ ih
  | shrLoan hv hP hout _ ih | activatedResBorrow hv hP hout _ ih
  | resLoan hv hP hout _ ih | activatedResLoan hv hP hout _ ih
  | cyclicResLoan hv hP hout _ ih | ifThenElse hv hP hout _ ih
  | bot hv hP hout _ ih | deadMutBorrow hv hP hout _ ih | deadShrBorrow hv hP hout _ ih =>
      subst hv hP hout
      have h := ih (hr.after_child rfl) heq
      simpa only [Value.anchorList, Value.folds] using h
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv hlookup hP hout _ ih =>
      subst hv hP hout
      have h := ih (hr.after_child hlookup) heq
      simpa only [Value.anchorList, Value.folds] using values_anchorList_set hlookup h
  | @fieldAdt v v_n out υ_f υ' T n cons αs τs υs ηs ζ φ f projs Pi hv hlookup hP hout _ ih =>
      subst hv hP hout
      have h := ih (hr.after_child hlookup) heq
      simp only [Value.anchorList, Value.folds, List.flatMap_cons]
      exact congrArg (foldAnchors (ηs, ζ) ++ ·) (values_anchorList_set hlookup h)
  | @fieldVariants v v_n out υ_f υ' T n τs υs V f projs Pi hv hlookup hP hout _ ih =>
      subst hv hP hout
      have h := ih (hr.after_child hlookup) heq
      simp only [Value.anchorList, Value.folds, List.flatMap_cons]
      exact congrArg (foldAnchors ([], none) ++ ·) (values_anchorList_set hlookup h)

private theorem Env.anchors_update_of_eq {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (heq : out.anchorList = root.anchorList) :
    (Ω.update i out).anchors = Ω.anchors := by
  have e : ∀ E : Env, E.anchors = E.bindings.flatMap (fun p => p.2.anchorList) := fun E => by
    simp only [Env.anchors, Env.folds, List.flatMap_assoc, Value.anchorList]
  rw [e, e, Env.bindings_update Ω i out hget]
  exact flatMap_set_eq (fun p : BC.Binder × Value => p.2.anchorList) hget heq

/-- A hidden lifetime `a` cannot be `≤ y` in `Γ^Ω` for any lifetime `y` in the BC view of a named
    binding (`HiddenWf` + `UpWf`). -/
private theorem not_lftLe_named_toBC {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω) {x : String} {root : Value}
    (hmem : (BC.Binder.named x, root) ∈ Ω.bindings) {a y : Lifetime} (ha : a ∈ Ω.hidden)
    (hy : y ∈ root.toBC.lifetimes) : ¬ BC.LftLe (Env.hctx Γ Ω) (some a) (some y) := by
  intro hle
  rcases Env.hctx_lftLe_hidden hhw.not_live hup hle a rfl ha with
    ⟨z, hz, hzh⟩ | ⟨c, hcu, z, hz, hleΓ⟩
  · cases hz
    exact hhw.not_mem_named hmem y hy hzh
  · cases hz
    exact hup.2.1 c hcu y hleΓ x root hmem hy

/-- A lifetime hidden by an unanchored fold `(ηs, none) ∈ Ω.folds` has no incoming anchor step
    under `Ω.hidden.Nodup`. -/
private theorem unanchored_not_anchorStep {Ω : Env} (hnodup : Ω.hidden.Nodup)
    {ηs : List Lifetime} (hf : (ηs, none) ∈ Ω.folds) {u : Lifetime} (hu : u ∈ ηs) :
    ∀ ζ, ¬ Env.AnchorStep Ω ζ u := by
  intro ζ hstep
  have hmemA : (ζ, u) ∈ Ω.anchors := hstep.1
  rw [Env.anchors] at hmemA
  obtain ⟨f, hfm, hfa⟩ := List.mem_flatMap.mp hmemA
  obtain ⟨ηs', ζ'⟩ := f
  cases ζ' with
  | none => simp [foldAnchors] at hfa
  | some ζ₀ =>
      simp only [foldAnchors, Option.toList, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at hfa
      obtain ⟨u', hu', hpair⟩ := List.mem_map.mp hfa
      injection hpair with hζ_eq hu_eq
      subst hζ_eq hu_eq
      rw [Env.hidden_eq_folds] at hnodup
      have hpw := (List.nodup_flatMap.mp hnodup).2
      obtain ⟨i₁, hi₁, hget₁⟩ := List.getElem_of_mem hf
      obtain ⟨i₂, hi₂, hget₂⟩ := List.getElem_of_mem hfm
      have hne : i₁ ≠ i₂ := by
        intro he
        subst he
        rw [hget₁] at hget₂
        injection hget₂ with _ hnone
        cases hnone
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hdisj := (List.pairwise_iff_getElem.mp hpw) i₁ i₂ hi₁ hi₂ hlt
        rw [hget₁, hget₂] at hdisj
        exact hdisj hu hu'
      · have hdisj := (List.pairwise_iff_getElem.mp hpw) i₂ i₁ hi₂ hi₁ hgt
        rw [hget₁, hget₂] at hdisj
        exact hdisj hu' hu

/-! ### Part 4: The cascade (`rb_cascade`) and full pass (`Env.SimInvariant.rbRealize`) -/

private theorem adt_toBC_folded {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} :
    (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC =
      BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs := by
  simp only [Value.toBC, BC.Ty.adt.injEq, true_and, and_true]
  induction αs with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons] at ih ⊢
      rw [← ih]
      cases a with
      | none => rfl
      | some _ => rfl

/-- The relation carried by `rb_cascade` / `Env.SimInvariant.rbRealize`. -/
private def RbStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
    Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
    Ω'.outFrames = Ω.outFrames ∧ Ω'.upConstraints = Ω.upConstraints ∧
    (∀ Γ₀ : BC.LftCtx,
      (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
      ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)

private theorem RbStep.refl {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : RbStep D Δ Γ Ω Ω :=
  ⟨.refl, hinv, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩

private theorem RbStep.trans {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    (h₁ : RbStep D Δ Γ Ω Ω₁) (h₂ : RbStep D Δ Γ Ω₁ Ω₂) : RbStep D Δ Γ Ω Ω₂ :=
  ⟨h₁.1.trans h₂.1, h₂.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
    h₂.2.2.2.2.1.trans h₁.2.2.2.2.1, h₂.2.2.2.2.2.1.trans h₁.2.2.2.2.2.1,
    h₂.2.2.2.2.2.2.1.trans h₁.2.2.2.2.2.2.1, fun Γ₀ h => h₂.2.2.2.2.2.2.2 Γ₀ (h₁.2.2.2.2.2.2.2 Γ₀ h)⟩

/-- Strict lexicographic progress on `(Ω.rlTrueCount, Ω.openRbCount)`. -/
private def RbProg (Ω Ω' : Env) : Prop :=
  Ω'.rlTrueCount < Ω.rlTrueCount ∨
    (Ω'.rlTrueCount = Ω.rlTrueCount ∧ Ω'.openRbCount < Ω.openRbCount)

private theorem RbProg.of_le {Ω Ω₁ Ω₂ : Env} (hrl : Ω₁.rlTrueCount ≤ Ω.rlTrueCount)
    (hrb : Ω₁.openRbCount ≤ Ω.openRbCount) (h : RbProg Ω₁ Ω₂) : RbProg Ω Ω₂ := by
  rcases h with h | ⟨h1, h2⟩
  · exact .inl (by omega)
  · by_cases hlt : Ω₁.rlTrueCount < Ω.rlTrueCount
    · exact .inl (by omega)
    · exact .inr ⟨by omega, by omega⟩

/-- **The reserved-borrow retarget cascade**: from a container of a current-frame `resBorrow` with
    hidden initial lifetime `a`, on a folded spine outside any fold hiding `a`'s chain, whose target
    type `κ` contains no lifetime `y` with `a ≤ y` in `Γ^Ω`, a composite `Reorg` step strictly
    lowering `(Ω.rlTrueCount, Ω.openRbCount)`. -/
private theorem rb_cascade {Δ : TyVarCtx} {Γ : BC.LftCtx} {Θ : BC.LftCtx} {a : Lifetime} :
    ∀ (N M : Nat) {Ω : Env} {i : Nat} {x : String} {root : Value} {Q : PathElems}
      {e : PathElem} {c : Value} {κ : BC.Ty} {P : PathElems}
      {res : Bool} {ℓ : LoanId} {α β₀ : Lifetime} {τ_p : BC.Ty} {τs : List BC.Ty}
      {β : Option Lifetime} {τ_f_0 τ_f : BC.Ty},
    c.adtCount = N → sizeOf κ = M →
    Env.SimInvariant D Δ Γ [] Ω → Env.hctx Γ Ω = Θ → a ∈ Ω.hidden →
    i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
    RC608.Cont D root Q e c κ → root.PinAlong (Q ++ e :: P) →
    Ω.PinnablePath a ⟨i, Q ++ e :: P⟩ →
    Read c P (.resBorrow res ℓ a α τ_p τs β₀ β τ_f_0 τ_f) →
    BC.LftLe Θ (some a) (some α) →
    (∀ y ∈ κ.lifetimes, ¬ BC.LftLe Θ (some a) (some y)) →
    (∀ y ∈ κ.lifetimes, y ∈ Ω.hidden → root.InsideFoldedHidingAlong (Q ++ [e]) y) →
    ∃ Ω', RbStep D Δ Γ Ω Ω' ∧ RbProg Ω Ω' := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
  intro Ω i x root Q e c κ P res ℓ α β₀ τ_p τs β τ_f_0 τ_f hN hM hinv hΘ ha hcur hget hcont
    hpa hpin hrRb hα hgood hcont_hid
  have hrc : Read root (Q ++ [e]) c := hcont.read
  have hdvp : Env.DeadVisiblePinnedP (fun _ => False) Ω := fun _ _ _ _ _ _ _ _ _ h => h.elim
  obtain ⟨c', out, X', hwAll, hrX', hnX', hcX', hstep, hget', hexact, hsc, hvl, hadt, hres, hu,
    hu', hrl, _⟩ :=
    RC608.rc_step (A := fun _ => False) hinv hdvp hcur hget (Value.PinAlong.prefix hpa) hcont
      hcont_hid
  set Ω₁ := Ω.update i out
  obtain ⟨hr_st, hinv₁, hto_st, -, hhid₁, -, hfr_st, -, -, -⟩ := hstep
  have hancEq : Ω₁.anchors = Ω.anchors :=
    Env.anchors_update_of_eq hget (Write.anchorList_eq hwAll hrc (Subtype.anchorList_eq hsc))
  have hanc₁ : ∀ q, q ∈ Ω₁.anchors ↔ q ∈ Ω.anchors := fun q => by rw [hancEq]
  have hout₁ : Ω₁.outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have hrbStep₁ : RbStep D Δ Γ Ω Ω₁ :=
    ⟨hr_st, hinv₁, hto_st, hhid₁, hancEq, hout₁, Env.upConstraints_update Ω i out, hfr_st.1⟩
  have hΘ₁ : Env.hctx Γ Ω₁ = Θ := by
    rw [← hΘ]
    exact Env.hctx_congr (fun z => by rw [hhid₁]) hanc₁ (Env.upConstraints_update Ω i out)
  have hchain : Env.chain Ω₁ a = Env.chain Ω a :=
    Env.chain_congr_perm (fun z => by rw [hhid₁]) hanc₁ a
  have hcur₁ : i < Ω₁.curFrame.bindings.length := by
    rw [Env.curFrame_bindings_length_update]
    exact hcur
  have ha₁ : a ∈ Ω₁.hidden := by rw [hhid₁]; exact ha
  /- openRbCount additivity across `hwAll` and `Ω.update i out` -/
  have hpaQe : root.PinAlong (Q ++ [e]) := by
    have hp : root.PinAlong ((Q ++ [e]) ++ P) := by simpa using hpa
    exact Value.PinAlong.prefix hp
  have hrbW := hwAll.openRbCount_add hrc hpaQe.bot_not_mem hpaQe.noVml
  have hrbE := openRbCount_update_add (out := out) hget
  have hrbAdd : Ω₁.openRbCount + c.openRbCount = Ω.openRbCount + c'.openRbCount := by
    dsimp only [Ω₁]
    omega
  /- extract source pinnability of `c` -/
  set H : Lifetime → Prop := fun η => η = a ∨ η ∈ Ω.chain a
  obtain ⟨x₀, root₀, hget₀, hpal⟩ := hpin
  rw [hget] at hget₀
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget₀)
  have hpal' : root.PinnableAlong H ((Q ++ [e]) ++ P) := by
    rw [List.append_assoc, List.singleton_append]
    exact hpal
  have hpc : c.PinnableAlong H P := RC608.pinnable_suffix hpal' hrc
  have hvarAll : PathElem.var ∉ (Q ++ [e]) ++ P := by
    have := hpa.var_not_mem
    simpa using this
  have hvarP : PathElem.var ∉ P := fun h => hvarAll (List.mem_append_right _ h)
  have hvarQe : PathElem.var ∉ Q ++ [e] := fun h => hvarAll (List.mem_append_left _ h)
  obtain ⟨hrbc, hfwd⟩ := Subtype.fwd_rb H hsc hvl
  have horig := (RC608.Subtype.origin hsc hvl).2
  obtain ⟨hrlc, hrlc'⟩ := RC608.rlTrueCount_le (fun r hr => horig r (.inl hr)) hres hu hu'
  have hrl₁ : Ω₁.rlTrueCount ≤ Ω.rlTrueCount := by omega
  have hrb₁ : Ω₁.openRbCount ≤ Ω.openRbCount := by omega
  rcases hfwd P res ℓ a α τ_p τs β₀ β τ_f_0 τ_f hrRb (RC608.pinW_of_pinnable hpc) hvarP with hlost |
    ⟨P', res', α', τs', β', τ_f', hr', hpw', hv', hle, hrlon⟩
  · /- Case 1: reserved borrow dropped out of `openRbCount` -/
    have hlt : Ω₁.openRbCount < Ω.openRbCount := by omega
    refine ⟨Ω₁, hrbStep₁, ?_⟩
    by_cases hrlt : Ω₁.rlTrueCount < Ω.rlTrueCount
    · exact .inl hrlt
    · exact .inr ⟨by omega, hlt⟩
  by_cases hflip : ∃ P₁ e₁ P₂ u r, P' = P₁ ++ e₁ :: P₂ ∧ Read c' P₁ u ∧
      u.resLoanFlag = some (r, false)
  · /- Case 2: a `resLoan` on `P'` flipped `true ↦ false` -/
    obtain ⟨P₁, e₁, P₂, u, r, rfl, hu₁, hfl⟩ := hflip
    have hrF : r ∈ c'.resFalseLoans := Read.mem_resFalseLoans hu₁ hfl
    obtain ⟨Q₁, e₂, R₂, u₀, hP₀, hu₀, hid₀⟩ :=
      hrlon r ⟨P₁, e₁, P₂, u, rfl, hu₁, by
        cases u with
        | resLoan =>
            simp only [Value.resLoanFlag, Option.some.injEq, Prod.mk.injEq] at hfl
            simp [Value.resLoanId, hfl.1]
        | _ => simp [Value.resLoanFlag] at hfl⟩
    have htrue := Value.resLoanFlag_of_not_pinBlocks hid₀ (hpc Q₁ e₂ R₂ u₀ hP₀ hu₀)
    have hrT : r ∈ RC608.rlT c := RC608.mem_rlT_of_read hu₀ htrue
    have hnT : r ∉ RC608.rlT c' := fun h => RC608.rlT_disjoint hu' h hrF
    have := hrlc' r hrT hnT
    exact ⟨Ω₁, hrbStep₁, .inl (by omega)⟩
  /- Case 3: reserved borrow survived at a pinnable path of `c'` -/
  have hpc' : c'.PinnableAlong H P' := RC608.pinnable_of_pinW hpw' fun P₁ e₁ P₂ u r hP hu₁ hfl =>
    hflip ⟨P₁, e₁, P₂, u, r, hP, hu₁, hfl⟩
  have hpa' : c'.PinAlong P' := Value.PinnableAlong.pinAlong hr' hpc' hv'
  have hrOut : Read out (Q ++ [e]) c' := hwAll.readback
  have hpinOut : out.PinnableAlong H ((Q ++ [e]) ++ P') :=
    RC608.pinnable_append (Write.pinnableAlong_leaf hwAll (RC608.pinnable_prefix hpal')) hrOut
      hpc'
  have hrRb' : Read out ((Q ++ [e]) ++ P') (.resBorrow res' ℓ a α' τ_p τs' β₀ β' τ_f_0 τ_f') :=
    hrOut.append hr'
  have hvarNew : PathElem.var ∉ (Q ++ [e]) ++ P' := fun h =>
    (List.mem_append.mp h).elim hvarQe hv'
  have hpaOut : out.PinAlong ((Q ++ [e]) ++ P') :=
    Value.PinnableAlong.pinAlong hrRb' hpinOut hvarNew
  have hpin₁ : Ω₁.PinnablePath a ⟨i, Q ++ e :: P'⟩ :=
    ⟨x, out, hget', by
      rw [hchain]
      rw [List.append_assoc, List.singleton_append] at hpinOut
      exact hpinOut⟩
  have hl₁ : Ω₁.lookup i = some out := by simp [Env.lookup, hget']
  have hα' : BC.LftLe Θ (some a) (some α') := .trans hα (hΘ ▸ hle)
  have hcons₁ : Env.consAnonList [] Ω₁ = Ω₁ := Env.consAnonList_nil Ω₁
  have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := hcons₁ ▸ hinv₁.core.wellFormedAndLive
  have hhw₁ : Env.HiddenWf Γ Ω₁ := hcons₁ ▸ hinv₁.hiddenWf
  have hup₁ : Env.UpWf Γ Ω₁ := hcons₁ ▸ hinv₁.upWf
  have hmem₁ : (BC.Binder.named x, out) ∈ Ω₁.bindings := List.mem_of_getElem? hget'
  rcases RC608.frontier hr' hpa' with hvis | ⟨P₁, e₁, P₂, F, d, rfl, hv₁, hrF, hpF, hnF, hrd, hpd⟩
  · /- Impossible: `res' = true` because `a ∈ Ω₁.hidden ⊆ Θ.live` and `a ≤ α'`, so `α' ∈ κ.lifetimes` -/
    exfalso
    have hwfRb := (hwf₁.bindingsWf _ hmem₁).read_at (by simpa using hrRb') hwf₁.declsWf
    have hresTrue : res' = true := by
      cases res' with
      | true => rfl
      | false =>
          have hdead := hwfRb.2.2.2.1 rfl
          rw [hΘ₁] at hdead
          exact absurd (hα'.live (hΘ₁ ▸ (Env.hctx_live_mem_iff Γ Ω₁ a).2 (.inr ha₁)))
            hdead.not_live
    subst hresTrue
    have hαmem : α' ∈ κ.lifetimes := by
      rw [← hexact]
      refine Read.toBC_lifetimes_subset hr' hvis ?_
      simp [Value.toBC, BC.Ty.lifetimes]
    exact hgood α' hαmem hα'
  /- Below the first opaque node `F` of `c'`: recurse on strictly smaller `(adtCount, sizeOf κ)` -/
  have hFsub : F.toBC.lifetimes ⊆ κ.lifetimes := hexact ▸ Read.toBC_lifetimes_subset hrF hv₁
  have hFsize : sizeOf F.toBC ≤ sizeOf κ := hexact ▸ RC608.sizeOf_toBC_le_of_visible hrF hv₁
  have hrF₂ : Read out (Q ++ e :: P₁) F := by simpa using hrOut.append hrF
  have hdc : d.adtCount ≤ c'.adtCount := RC608.adtCount_read_le
    (hrF.append (Read.cons_iff.mpr ⟨d, Value.pinChildAt_childAt hpF, .base rfl rfl⟩))
  have hpath : Q ++ e :: (P₁ ++ e₁ :: P₂) = (Q ++ e :: P₁) ++ e₁ :: P₂ := by simp
  have hpaN : out.PinAlong ((Q ++ e :: P₁) ++ e₁ :: P₂) := by
    rw [← hpath]
    simpa using hpaOut
  have hpinN : Ω₁.PinnablePath a ⟨i, (Q ++ e :: P₁) ++ e₁ :: P₂⟩ := by
    rw [← hpath]
    exact hpin₁
  rcases RC608.opaque_cases hpF hnF (fun T n τs vs V he => by
      subst he
      exact ((hwf₁.bindingsWf _ hmem₁).read_at hrF₂ hwf₁.declsWf).variants_lt_length_ksb) with
    ⟨τ₂, hs₂, rfl, hc₂⟩ | ⟨T, n, hdr, τs_f, vs_f, ηs_f, ζ_f, φ_f, k, rfl, rfl, hkd⟩
  · /- Activated node (ARL / ARB) -/
    have hcont₂ : RC608.Cont D out (Q ++ e :: P₁) .loan d τ₂ := .inl ⟨_, hrF₂, hs₂, rfl, hc₂⟩
    have hgood₂ : ∀ y ∈ τ₂.lifetimes, ¬ BC.LftLe Θ (some a) (some y) := fun y hy =>
      hgood y (hFsub (Value.actStored_lifetimes_m473A hs₂ hy))
    have hcont_hid₂ : ∀ y ∈ τ₂.lifetimes, y ∈ Ω₁.hidden →
        out.InsideFoldedHidingAlong ((Q ++ e :: P₁) ++ [.loan]) y := fun y hy hyh => by
      have hyk : y ∈ κ.lifetimes := hFsub (Value.actStored_lifetimes_m473A hs₂ hy)
      simpa [List.append_assoc] using RC608.write_insideFoldedHidingAlong_above (R := P₁ ++ [.loan])
        hwAll (hcont_hid y hyk (by rwa [hhid₁] at hyh))
    have hsz : sizeOf τ₂ < M := hM ▸ lt_of_lt_of_le (RC608.actStored_size hs₂) hFsize
    by_cases hlt : d.adtCount < N
    · obtain ⟨Ω₂, hst₂, hpr₂⟩ := ihN _ hlt (sizeOf τ₂) rfl rfl hinv₁ hΘ₁ ha₁ hcur₁ hget'
        hcont₂ hpaN hpinN hrd hα' hgood₂ hcont_hid₂
      exact ⟨Ω₂, hrbStep₁.trans hst₂, hpr₂.of_le hrl₁ hrb₁⟩
    · have hdN : d.adtCount = N := by omega
      obtain ⟨Ω₂, hst₂, hpr₂⟩ := ihM _ hsz hdN rfl hinv₁ hΘ₁ ha₁ hcur₁ hget'
        hcont₂ hpaN hpinN hrd hα' hgood₂ hcont_hid₂
      exact ⟨Ω₂, hrbStep₁.trans hst₂, hpr₂.of_le hrl₁ hrb₁⟩
  · /- Unanchored headed folded ADT -/
    have hpaF : out.PinAlong (Q ++ e :: P₁) := Value.PinAlong.prefix hpaN
    have hζ : ζ_f = none := Read.adt_anchor_none hhw₁ (p := (.named x, out)) hmem₁ hrF₂
      hpaF.bot_not_mem
    subst hζ
    have hwfF := Value.WellFormed.read_at_spine hrF₂ (hwf₁.bindingsWf _ hmem₁)
      (Value.PinAlong.foldedSpine _ hpaF)
    obtain ⟨T_d, hT, hcons, -, -, -, -, -, hlen, -, -, -, -⟩ := hwfF
    obtain ⟨αs_f, θ_f, rfl⟩ : ∃ αs_f θ_f, hdr = some (αs_f, θ_f) := by
      cases hdr with
      | none => exact absurd (hcons.mpr rfl) (by simp)
      | some h => exact ⟨h.1, h.2, rfl⟩
    simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
    obtain ⟨hkv, -⟩ := List.getElem?_eq_some_iff.mp hkd
    have hk' : k < (T_d.fieldTypesExists n αs_f τs_f (ηs_f.map some)).length := hlen ▸ hkv
    have hcont₂ : RC608.Cont D out (Q ++ e :: P₁) (.field k) d
        (T_d.fieldTypesExists n αs_f τs_f (ηs_f.map some))[k] :=
      .inr ⟨T, n, αs_f, θ_f, τs_f, vs_f, ηs_f, φ_f, k, T_d, hrF₂, rfl, hkd, hT, hk', rfl⟩
    have hgood₂ : ∀ y ∈ (T_d.fieldTypesExists n αs_f τs_f (ηs_f.map some))[k].lifetimes,
        ¬ BC.LftLe Θ (some a) (some y) := by
      intro y hy hle_y
      rcases ABS.mem_fieldTypes_lifetimes (T := T) (List.getElem?_eq_getElem hk') hy with h | h
      · exact hgood y (hFsub (by simpa only [adt_toBC_folded] using h)) hle_y
      · have hyη : y ∈ ηs_f := by simpa using h
        have hyh : y ∈ Ω₁.hidden :=
          (EnvRead.base (π := ⟨i, Q ++ e :: P₁⟩) hl₁ hrF₂).hidden_subset y
            (by simp [Value.hidden, hyη])
        by_cases hya : y = a
        · subst hya
          obtain ⟨x₁, root₁, hget₁, hpal₁⟩ := hpinN
          rw [hget'] at hget₁
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget₁)
          exact hpal₁ (Q ++ e :: P₁) (.field k) P₂ _ rfl hrF₂
            ⟨y, hyη, .inl rfl⟩
        · have hfmem : (ηs_f, none) ∈ Ω₁.folds :=
            EnvRead.mem_folds (π := ⟨i, Q ++ e :: P₁⟩) (.base hl₁ hrF₂)
          obtain ⟨ζ, hζ⟩ := Env.hctx_lftLe_hidden_anchored hhw₁.not_live hup₁ ha₁
            (hΘ₁ ▸ hle_y) hyh hya
          exact unanchored_not_anchorStep hhw₁.1 hfmem hyη ζ hζ
    have hcont_hid₂ : ∀ y ∈ (T_d.fieldTypesExists n αs_f τs_f (ηs_f.map some))[k].lifetimes,
        y ∈ Ω₁.hidden → out.InsideFoldedHidingAlong ((Q ++ e :: P₁) ++ [.field k]) y :=
      fun y hy hyh => by
        rcases ABS.mem_fieldTypes_lifetimes (T := T) (List.getElem?_eq_getElem hk') hy with h | h
        · have hyk : y ∈ κ.lifetimes :=
            hFsub (by simpa only [adt_toBC_folded] using h)
          simpa [List.append_assoc] using RC608.write_insideFoldedHidingAlong_above
            (R := P₁ ++ [.field k]) hwAll (hcont_hid y hyk (by rwa [hhid₁] at hyh))
        · exact ⟨Q ++ e :: P₁, .field k, [], T, n, some (αs_f, θ_f), τs_f, vs_f, ηs_f, none, φ_f,
            rfl, hrF₂, by simpa using h⟩
    have hlt : d.adtCount < N := by
      have h1 := (RC608.adtCount_child_lt (Value.pinChildAt_childAt hpF)).2 _ _ _ _ _ _ _ _ _ rfl
      have h2 := RC608.adtCount_read_le hrF
      omega
    obtain ⟨Ω₂, hst₂, hpr₂⟩ := ihN _ hlt _ rfl rfl hinv₁ hΘ₁ ha₁ hcur₁ hget'
      hcont₂ hpaN hpinN hrd hα' hgood₂ hcont_hid₂
    exact ⟨Ω₂, hrbStep₁.trans hst₂, hpr₂.of_le hrl₁ hrb₁⟩

/-- A single violation of `Env.RbCallReady Ω` yields an `RbStep` with strict progress `RbProg`. -/
private theorem rb_step_of_violator {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hnot : ¬ Env.RbCallReady Ω) :
    ∃ Ω', RbStep D Δ Γ Ω Ω' ∧ RbProg Ω Ω' := by
  classical
  have hcons : Env.consAnonList [] Ω = Ω := Env.consAnonList_nil Ω
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
  have hup : Env.UpWf Γ Ω := hcons ▸ hinv.upWf
  unfold Env.RbCallReady at hnot
  push Not at hnot
  obtain ⟨i, x, root, P, a, hcur, hget, ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hrRb, _⟩, ha,
    hsp, hnifhc⟩ := hnot
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hpa : root.PinAlong P := Value.FoldedSpineAlong.pinAlong P hsp
  have hwfRb := (hwf.bindingsWf _ hmem).read_at hrRb hwf.declsWf
  have hα : BC.LftLe (Env.hctx Γ Ω) (some a) (some α) := hwfRb.1
  have hresTrue : res = true := by
    cases res with
    | true => rfl
    | false =>
        have hdead := hwfRb.2.2.2.1 rfl
        exact absurd (hα.live ((Env.hctx_live_mem_iff Γ Ω a).2 (.inr ha))) hdead.not_live
  subst hresTrue
  have hgoodRoot : ∀ y ∈ root.toBC.lifetimes, ¬ BC.LftLe (Env.hctx Γ Ω) (some a) (some y) :=
    fun y hy => not_lftLe_named_toBC hhw hup hmem ha hy
  /- build `Ω.PinnablePath a ⟨i, P⟩` from `hsp` and `hnifhc` -/
  have hpin : Ω.PinnablePath a ⟨i, P⟩ := by
    refine ⟨x, root, hget, fun P₁ e P₂ w hP hrw hblk => ?_⟩
    change P = P₁ ++ e :: P₂ at hP
    rw [hP] at hsp
    obtain ⟨η, hη, hηc⟩ := Value.FoldedSpineAlong.blocker_ownHidden_m112D hsp hrw hblk
    obtain ⟨T, n, cons, hdr, τs', vs, ηs, ζ, φ, rfl, hηs⟩ := Value.ownHidden_mem hη
    cases cons with
    | true =>
        obtain ⟨_, _, _, _, _, _, hcons_nil, -⟩ := (hwf.bindingsWf _ hmem).read_at hrw hwf.declsWf
        have he := (hcons_nil rfl).1
        subst he
        simp at hηs
    | false =>
        exact hnifhc ⟨P₁, e, P₂, T, n, hdr, τs', vs, ηs, ζ, φ, hP, hrw,
          hηc.imp (fun he => by subst he; exact hηs) (fun hc => ⟨η, hηs, hc⟩)⟩
  rcases RC608.frontier hrRb hpa with hvis | ⟨P₁, e₁, P₂, F, d, rfl, hv₁, hrF, hpF, hnF, hrd, _⟩
  · exfalso
    have hαmem : α ∈ root.toBC.lifetimes :=
      Read.toBC_lifetimes_subset hrRb hvis (by simp [Value.toBC, BC.Ty.lifetimes])
    exact hgoodRoot α hαmem hα
  have hFsub : F.toBC.lifetimes ⊆ root.toBC.lifetimes := Read.toBC_lifetimes_subset hrF hv₁
  have hcont_hid_root : ∀ y ∈ F.toBC.lifetimes, y ∈ Ω.hidden → False := fun y hy hyh =>
    hhw.not_mem_named hmem y (hFsub hy) hyh
  rcases RC608.opaque_cases hpF hnF (fun T n τs vs V he => by
      subst he
      exact ((hwf.bindingsWf _ hmem).read_at hrF hwf.declsWf).variants_lt_length_ksb) with
    ⟨τ₂, hs₂, rfl, hc₂⟩ | ⟨T, n, hdr, τs_f, vs_f, ηs_f, ζ_f, φ_f, k, rfl, rfl, hkd⟩
  · have hcont : RC608.Cont D root P₁ .loan d τ₂ := .inl ⟨_, hrF, hs₂, rfl, hc₂⟩
    have hgood : ∀ y ∈ τ₂.lifetimes, ¬ BC.LftLe (Env.hctx Γ Ω) (some a) (some y) := fun y hy =>
      hgoodRoot y (hFsub (Value.actStored_lifetimes_m473A hs₂ hy))
    have hcont_hid : ∀ y ∈ τ₂.lifetimes, y ∈ Ω.hidden →
        root.InsideFoldedHidingAlong (P₁ ++ [.loan]) y := fun y hy hyh =>
      (hcont_hid_root y (Value.actStored_lifetimes_m473A hs₂ hy) hyh).elim
    exact rb_cascade (Θ := Env.hctx Γ Ω) d.adtCount (sizeOf τ₂) rfl rfl hinv rfl ha hcur hget
      hcont hpa hpin hrd hα hgood hcont_hid
  · have hpaF : root.PinAlong P₁ := Value.PinAlong.prefix hpa
    have hζ : ζ_f = none := Read.adt_anchor_none hhw (p := (.named x, root)) hmem hrF
      hpaF.bot_not_mem
    subst hζ
    have hwfF := Value.WellFormed.read_at_spine hrF (hwf.bindingsWf _ hmem)
      (Value.PinAlong.foldedSpine _ hpaF)
    obtain ⟨T_d, hT, hcons, -, -, -, -, -, hlen, -, -, -, -⟩ := hwfF
    obtain ⟨αs_f, θ_f, rfl⟩ : ∃ αs_f θ_f, hdr = some (αs_f, θ_f) := by
      cases hdr with
      | none => exact absurd (hcons.mpr rfl) (by simp)
      | some h => exact ⟨h.1, h.2, rfl⟩
    simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
    obtain ⟨hkv, -⟩ := List.getElem?_eq_some_iff.mp hkd
    have hk' : k < (T_d.fieldTypesExists n αs_f τs_f (ηs_f.map some)).length := hlen ▸ hkv
    have hcont : RC608.Cont D root P₁ (.field k) d
        (T_d.fieldTypesExists n αs_f τs_f (ηs_f.map some))[k] :=
      .inr ⟨T, n, αs_f, θ_f, τs_f, vs_f, ηs_f, φ_f, k, T_d, hrF, rfl, hkd, hT, hk', rfl⟩
    have hgood : ∀ y ∈ (T_d.fieldTypesExists n αs_f τs_f (ηs_f.map some))[k].lifetimes,
        ¬ BC.LftLe (Env.hctx Γ Ω) (some a) (some y) := by
      intro y hy hle_y
      rcases ABS.mem_fieldTypes_lifetimes (T := T) (List.getElem?_eq_getElem hk') hy with h | h
      · exact hgoodRoot y (hFsub (by simpa only [adt_toBC_folded] using h)) hle_y
      · have hyη : y ∈ ηs_f := by simpa using h
        have hyh : y ∈ Ω.hidden :=
          (EnvRead.base (π := ⟨i, P₁⟩) hl hrF).hidden_subset y (by simp [Value.hidden, hyη])
        by_cases hya : y = a
        · subst hya
          exact hnifhc ⟨P₁, .field k, P₂, T, n, some (αs_f, θ_f), τs_f, vs_f, ηs_f, none, φ_f,
            rfl, hrF, .inl hyη⟩
        · have hfmem : (ηs_f, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨i, P₁⟩) (.base hl hrF)
          obtain ⟨ζ, hζ⟩ := Env.hctx_lftLe_hidden_anchored hhw.not_live hup ha hle_y hyh hya
          exact unanchored_not_anchorStep hhw.1 hfmem hyη ζ hζ
    have hcont_hid : ∀ y ∈ (T_d.fieldTypesExists n αs_f τs_f (ηs_f.map some))[k].lifetimes,
        y ∈ Ω.hidden → root.InsideFoldedHidingAlong (P₁ ++ [.field k]) y := fun y hy hyh => by
      rcases ABS.mem_fieldTypes_lifetimes (T := T) (List.getElem?_eq_getElem hk') hy with h | h
      · exact (hcont_hid_root y (by simpa only [adt_toBC_folded] using h) hyh).elim
      · exact ⟨P₁, .field k, [], T, n, some (αs_f, θ_f), τs_f, vs_f, ηs_f, none, φ_f,
          rfl, hrF, by simpa using h⟩
    exact rb_cascade (Θ := Env.hctx Γ Ω) d.adtCount
      (sizeOf (T_d.fieldTypesExists n αs_f τs_f (ηs_f.map some))[k]) rfl rfl hinv rfl ha hcur
      hget hcont hpa hpin hrd hα hgood hcont_hid

/-- **The reserved-borrow realization pass** establishing `Env.RbCallReady Ω'` via strong
    lexicographic induction on `(Ω.rlTrueCount, Ω.openRbCount)`. -/
theorem Env.SimInvariant.rbRealize {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧ Env.RbCallReady Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      Ω'.outFrames = Ω.outFrames ∧ Ω'.upConstraints = Ω.upConstraints ∧
      (∀ Γ₀ : BC.LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) := by
  classical
  suffices hmain : ∀ (M₁ M₂ : Nat) (E : Env),
      E.rlTrueCount = M₁ → E.openRbCount = M₂ → Env.SimInvariant D Δ Γ [] E →
      ∃ E', RbStep D Δ Γ E E' ∧ Env.RbCallReady E' by
    obtain ⟨Ω', ⟨hr, hi, hto, hhid, hanc, hout, hup, hvar⟩, hrb⟩ :=
      hmain Ω.rlTrueCount Ω.openRbCount Ω rfl rfl hinv
    exact ⟨Ω', hr, hi, hrb, hto, hhid, hanc, hout, hup, hvar⟩
  intro M₁
  induction M₁ using Nat.strong_induction_on with
  | _ M₁ ih₁ =>
  intro M₂
  induction M₂ using Nat.strong_induction_on with
  | _ M₂ ih₂ =>
  intro E h₁ h₂ hinvE
  by_cases hready : Env.RbCallReady E
  · exact ⟨E, RbStep.refl hinvE, hready⟩
  · obtain ⟨E₁, hst₁, hprog⟩ := rb_step_of_violator hinvE hready
    rcases hprog with hlt₁ | ⟨heq₁, hlt₂⟩
    · obtain ⟨E₂, hst₂, hrb₂⟩ := ih₁ E₁.rlTrueCount (h₁ ▸ hlt₁) E₁.openRbCount E₁ rfl rfl hst₁.2.1
      exact ⟨E₂, hst₁.trans hst₂, hrb₂⟩
    · obtain ⟨E₂, hst₂, hrb₂⟩ := ih₂ E₁.openRbCount (h₂ ▸ hlt₂) E₁ (heq₁.trans h₁) rfl hst₁.2.1
      exact ⟨E₂, hst₁.trans hst₂, hrb₂⟩

/-! ### Part 5: Preservation of `Env.RbCallReady` by `Env.RealStepClass_m75D` -/

/-- Weak folded spine: identical to `Value.FoldedSpineAlong`, except it enters `.resLoan _` for
    both `res = true` and `res = false`. -/
def Value.FoldedSpineW : Value → PathElems → Prop
  | _, [] => True
  | .box v, .deref :: P => v.FoldedSpineW P
  | .mutBorrow _ _ _ _ _ v, .deref :: P => v.FoldedSpineW P
  | .tuple vs, .field i :: P => ∃ v, vs[i]? = some v ∧ v.FoldedSpineW P
  | .adt _ _ _ _ _ vs _ _ _, .field i :: P => ∃ v, vs[i]? = some v ∧ v.FoldedSpineW P
  | .variants _ _ _ vs _, .field i :: P => ∃ v, vs[i]? = some v ∧ v.FoldedSpineW P
  | .fakeMutLoan _ v, .loan :: P => v.FoldedSpineW P
  | .shrLoan _ _ _ v, .loan :: P => v.FoldedSpineW P
  | .resLoan _ _ _ _ _ v _ _ _ _ _, .loan :: P => v.FoldedSpineW P
  | .activatedResLoan _ _ _ _ _ v, .loan :: P => v.FoldedSpineW P
  | .activatedResBorrow _ _ _ _ v, .loan :: P => v.FoldedSpineW P
  | .ifThenElse _ _ v _ _, .ifThenElse :: P => v.FoldedSpineW P
  | _, _ :: _ => False

private theorem Value.FoldedSpineAlong.toW {P : PathElems} {v : Value}
    (h : v.FoldedSpineAlong P) : v.FoldedSpineW P := by
  induction P generalizing v with
  | nil => trivial
  | cons e P ih =>
      cases v with
      | box d | mutBorrow _ _ _ _ _ d =>
          cases e with
          | deref => exact ih h
          | _ => exact h.elim
      | tuple vs | adt _ _ _ _ _ vs _ _ _ | variants _ _ _ vs _ =>
          cases e with
          | field i =>
              obtain ⟨d, hd, h'⟩ := h
              exact ⟨d, hd, ih h'⟩
          | _ => exact h.elim
      | fakeMutLoan _ d | shrLoan _ _ _ d | activatedResLoan _ _ _ _ _ d
      | activatedResBorrow _ _ _ _ d =>
          cases e with
          | loan => exact ih h
          | _ => exact h.elim
      | resLoan res _ _ _ _ d _ _ _ _ _ =>
          cases res with
          | true =>
              cases e with
              | loan => exact ih h
              | _ => exact h.elim
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim
      | ifThenElse _ _ d _ _ =>
          cases e with
          | ifThenElse => exact ih h
          | _ => exact h.elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow
      | cyclicResBorrow | cyclicResLoan | bot | fnPtr =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim

private theorem Value.FoldedSpineW.toAlong {P : PathElems} {v : Value}
    (h : v.FoldedSpineW P) (hrl : ∀ r, v.RLOn P r → r ∉ v.resFalseLoans) :
    v.FoldedSpineAlong P := by
  induction P generalizing v with
  | nil => trivial
  | cons e P ih =>
      cases v with
      | box d | mutBorrow _ _ _ _ _ d =>
          cases e with
          | deref =>
              exact ih h fun r hr =>
                hrl r (PinOriginW.rlOn_cons.mpr (.inr ⟨d, rfl, hr⟩))
          | _ => exact h.elim
      | tuple vs | adt _ _ _ _ _ vs _ _ _ | variants _ _ _ vs _ =>
          cases e with
          | field i =>
              obtain ⟨d, hd, h'⟩ := h
              refine ⟨d, hd, ih h' fun r hr hm => ?_⟩
              exact hrl r (PinOriginW.rlOn_cons.mpr (.inr ⟨d, hd, hr⟩))
                (by
                  have hmem := List.mem_of_getElem? hd
                  simp only [Value.resFalseLoans]
                  clear h' hd hrl ih
                  induction vs with
                  | nil => cases hmem
                  | cons a as ihl =>
                      simp only [Values.resFalseLoans, List.mem_append]
                      rcases List.mem_cons.mp hmem with rfl | hmem'
                      · exact .inl hm
                      · exact .inr (ihl hmem'))
          | _ => exact h.elim
      | fakeMutLoan _ d | shrLoan _ _ _ d | activatedResLoan _ _ _ _ _ d
      | activatedResBorrow _ _ _ _ d =>
          cases e with
          | loan =>
              exact ih h fun r hr =>
                hrl r (PinOriginW.rlOn_cons.mpr (.inr ⟨d, rfl, hr⟩))
          | _ => exact h.elim
      | resLoan res ℓ _ _ _ d _ _ _ _ _ =>
          cases e with
          | loan =>
              cases res with
              | true =>
                  exact ih h fun r hr hm =>
                    hrl r (PinOriginW.rlOn_cons.mpr (.inr ⟨d, rfl, hr⟩))
                      (by simpa [Value.resFalseLoans] using hm)
              | false =>
                  exact absurd (by simp [Value.resFalseLoans])
                    (hrl ℓ (PinOriginW.rlOn_cons.mpr (.inl rfl)))
          | _ => exact h.elim
      | ifThenElse _ _ d _ _ =>
          cases e with
          | ifThenElse =>
              exact ih h fun r hr =>
                hrl r (PinOriginW.rlOn_cons.mpr (.inr ⟨d, rfl, hr⟩))
          | _ => exact h.elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow
      | cyclicResBorrow | cyclicResLoan | bot | fnPtr =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim

private theorem Value.FoldedSpineAlong.rlT_of_rlOn {P : PathElems} {v : Value} {r : LoanId}
    (hsp : v.FoldedSpineAlong P) (hrl : v.RLOn P r) : r ∈ RC608.rlT v := by
  induction P generalizing v with
  | nil => exact absurd hrl PinOriginW.rlOn_nil
  | cons e P ih =>
      rcases PinOriginW.rlOn_cons.mp hrl with hhead | ⟨c, hc, hrest⟩
      · cases v with
        | resLoan res ℓ _ _ _ d _ _ _ _ _ =>
            simp only [Value.resLoanId, Option.some.injEq] at hhead
            subst hhead
            cases res with
            | true => simp [RC608.rlT]
            | false =>
                cases e with
                | var | deref | loan | cycle | bot | field | ifThenElse => exact hsp.elim
        | _ => simp [Value.resLoanId] at hhead
      · cases v with
        | box d | mutBorrow _ _ _ _ _ d =>
            cases e with
            | deref =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                simpa [RC608.rlT] using ih hsp hrest
            | _ => exact hsp.elim
        | tuple vs | adt _ _ _ _ _ vs _ _ _ | variants _ _ _ vs _ =>
            cases e with
            | field i =>
                obtain ⟨d, hd, hsp'⟩ := hsp
                simp only [Value.childAt] at hc
                rw [hd] at hc
                cases hc
                have ih' := ih hsp' hrest
                have hmem := List.mem_of_getElem? hd
                simp only [RC608.rlT]
                clear hsp' hrest hd ih hrl
                induction vs with
                | nil => cases hmem
                | cons a as ihl =>
                    simp only [RC608.rlTs, List.mem_append]
                    rcases List.mem_cons.mp hmem with rfl | hmem'
                    · exact .inl ih'
                    · exact .inr (ihl hmem')
            | _ => exact hsp.elim
        | fakeMutLoan _ d | shrLoan _ _ _ d | activatedResLoan _ _ _ _ _ d
        | activatedResBorrow _ _ _ _ d =>
            cases e with
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                simpa [RC608.rlT] using ih hsp hrest
            | _ => exact hsp.elim
        | resLoan res _ _ _ _ d _ _ _ _ _ =>
            cases res with
            | true =>
                cases e with
                | loan =>
                    simp only [Value.childAt, Option.some.injEq] at hc
                    subst hc
                    simp only [RC608.rlT, ↓reduceIte, List.singleton_append, List.mem_cons]
                    exact .inr (ih hsp hrest)
                | _ => exact hsp.elim
            | false =>
                cases e with
                | var | deref | loan | cycle | bot | field | ifThenElse => exact hsp.elim
        | ifThenElse _ _ d _ _ =>
            cases e with
            | ifThenElse =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                simpa [RC608.rlT] using ih hsp hrest
            | _ => exact hsp.elim
        | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
        | pinnedMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow
        | cyclicResBorrow | cyclicResLoan | bot | fnPtr =>
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => exact hsp.elim

/-- No folded ADT on a strict prefix of `P` in `v` hides any lifetime satisfying `H`. -/
private def NoFoldHidingAlong (H : Lifetime → Prop) (v : Value) (P : PathElems) : Prop :=
  ∀ (Q : PathElems) (e : PathElem) (S : PathElems) (T : String) (n : Nat)
    (hdr : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool),
    P = Q ++ e :: S → Read v Q (.adt T n false hdr τs vs ηs ζ φ) → ∀ η ∈ ηs, ¬ H η

private theorem noFoldHidingAlong_iff_not_ifhc {Ω : Env} {v : Value} {P : PathElems}
    {a : Lifetime} :
    NoFoldHidingAlong (fun η => η = a ∨ η ∈ Ω.chain a) v P ↔
      ¬ v.InsideFoldedHidingChainAlong Ω P a := by
  constructor
  · rintro h ⟨Q, e, S, T, n, hdr, τs, vs, ηs, ζ, φ, hP, hr, hη | ⟨η, hη, hc⟩⟩
    · exact h Q e S T n hdr τs vs ηs ζ φ hP hr a hη (.inl rfl)
    · exact h Q e S T n hdr τs vs ηs ζ φ hP hr η hη (.inr hc)
  · intro h Q e S T n hdr τs vs ηs ζ φ hP hr η hη hH
    apply h
    refine ⟨Q, e, S, T, n, hdr, τs, vs, ηs, ζ, φ, hP, hr, ?_⟩
    rcases hH with rfl | hc
    · exact .inl hη
    · exact .inr ⟨η, hη, hc⟩

private theorem noFoldHidingAlong_cons_of_nonAdt {H : Lifetime → Prop} {v c : Value}
    {e : PathElem} {P : PathElems}
    (hc : v.childAt e = some c)
    (hnadt : ∀ T n hdr τs vs ηs ζ φ, v ≠ .adt T n false hdr τs vs ηs ζ φ)
    (h : NoFoldHidingAlong H c P) : NoFoldHidingAlong H v (e :: P) := by
  intro Q e' S T n hdr τs vs ηs ζ φ hP hr η hη
  cases Q with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact absurd rfl (hnadt T n hdr τs vs ηs ζ φ)
  | cons e₀ Q' =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP'⟩ := hP
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      rw [hc] at hd
      cases hd
      exact h Q' e' S T n hdr τs vs ηs ζ φ hP' hrd η hη

private theorem noFoldHidingAlong_cons_inv {H : Lifetime → Prop} {v c : Value}
    {e : PathElem} {P : PathElems} (hc : v.childAt e = some c)
    (h : NoFoldHidingAlong H v (e :: P)) : NoFoldHidingAlong H c P :=
  fun Q e' S T n hdr τs vs ηs ζ φ hP hr η hη =>
    h (e :: Q) e' S T n hdr τs vs ηs ζ φ (by simp [hP]) (Read.cons_iff.mpr ⟨c, hc, hr⟩) η hη

/-- **Backward tracking of `RbNeAt_m402A` along weak folded spines through ANY `Subtype`**
    (no `ResKept` needed, composing cleanly across `Subtype.transRule`). -/
private theorem Subtype.rbSpineBackW {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {N u : Value} (H : Lifetime → Prop) (h : Subtype D Δ Γ Α Λ N u) :
    ∀ {P : PathElems} {a : Lifetime},
      N.VmlLive Γ → u.RbNeAt_m402A P a → u.FoldedSpineW P → NoFoldHidingAlong H u P →
      ∃ P', N.RbNeAt_m402A P' a ∧ N.FoldedSpineW P' ∧ NoFoldHidingAlong H N P' ∧
        ∀ r, N.RLOn P' r → u.RLOn P r := by
  induction h with
  | refl he =>
      subst he
      intro P a _ hrb hsp hnf
      exact ⟨P, hrb, hsp, hnf, fun _ h => h⟩
  | transRule h₁ _ ih₁ ih₂ =>
      intro P a hvl hrb hsp hnf
      have hvl₁ := (Subtype.pinOriginW (fun _ => False) h₁ hvl).1
      obtain ⟨P₁, hrb₁, hsp₁, hnf₁, hrl₁⟩ := ih₂ hvl₁ hrb hsp hnf
      obtain ⟨P₀, hrb₀, hsp₀, hnf₀, hrl₀⟩ := ih₁ hvl hrb₁ hsp₁ hnf₁
      exact ⟨P₀, hrb₀, hsp₀, hnf₀, fun r hr => hrl₁ r (hrl₀ r hr)⟩
  | resBorrow hv hv' _ _ _ _ _ _ =>
      subst hv hv'
      intro P a _ hrb _ _
      obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := hrb
      cases P with
      | nil =>
          have he := Read.det hr (.base rfl rfl)
          cases he
          refine ⟨[], ⟨_, _, _, _, _, _, _, _, _, .base rfl rfl, hne⟩, trivial, ?_, ?_⟩
          · intro Q _ _ _ _ _ _ _ _ _ _ hnil
            cases Q with
            | nil => cases hnil
            | cons _ _ => cases hnil
          · intro _ hrl
            exact absurd hrl PinOriginW.rlOn_nil
      | cons e P =>
          obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | literalValue hv hv' | shrBorrow hv hv' | mutLoan hv hv' | cyclicMutLoan hv hv'
  | cyclicResBorrow hv hv' | fnPtr hv hv' | botBotEmpty hv hv' | symbolicElim hv hv'
  | symbolicSubtype hv hv' | cyclicMutBorrow hv hv' | pinnedMutBorrow hv hv'
  | cyclicResLoan hv hv' | virtualMutLoan hv hv' | deadMutBorrow hv hv' | deadShrBorrow hv hv'
  | botBotValue hv hv' | deadMutBorrowValue hv hv' | deadShrBorrowValue hv hv'
  | virtualMutLoanRight hv hv' | bot hv hv' =>
      subst hv hv'
      intro P a _ hrb hsp _
      cases P with
      | nil =>
          obtain ⟨_, _, _, _, _, _, _, _, _, hr, -⟩ := hrb
          cases Read.det hr (.base rfl rfl)
      | cons e P =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact hsp.elim
  | mutBorrowDeadRight hv' | shrBorrowDeadRight hv' =>
      subst hv'
      intro P a _ hrb hsp _
      cases P with
      | nil =>
          obtain ⟨_, _, _, _, _, _, _, _, _, hr, -⟩ := hrb
          cases Read.det hr (.base rfl rfl)
      | cons e P =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact hsp.elim
  | @virtualMutLoanDeadLeft _ _ _ _ _ _ _ _ _ _ hv hdead =>
      subst hv
      intro P a hvl _ _ _
      exfalso
      have hα := hvl [] _ _ _ _ _ (.base rfl rfl)
      cases hdead with
      | dead hdeq hn => cases hdeq; exact hn hα
      | emptyDead hdeq => cases hdeq
  | mutBorrow hv hv' _ _ _ ih | box hv hv' _ ih =>
      subst hv hv'
      intro P a hvl hrb hsp hnf
      cases P with
      | nil =>
          obtain ⟨_, _, _, _, _, _, _, _, _, hr, -⟩ := hrb
          cases Read.det hr (.base rfl rfl)
      | cons e P =>
          cases e with
          | deref =>
              obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := hrb
              obtain ⟨P', hrb', hsp', hnf', hrl'⟩ := ih
                (VmlLive.child hvl (E := .deref) rfl)
                ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr.after_child rfl, hne⟩
                hsp (noFoldHidingAlong_cons_inv (e := .deref) rfl hnf)
              obtain ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f', hrN, hne'⟩ := hrb'
              refine ⟨.deref :: P',
                ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f',
                  Read.cons_iff.mpr ⟨_, rfl, hrN⟩, hne'⟩,
                hsp',
                noFoldHidingAlong_cons_of_nonAdt (e := .deref) rfl
                  (fun _ _ _ _ _ _ _ _ h => by cases h) hnf',
                fun r hrl => ?_⟩
              rcases PinOriginW.rlOn_cons.mp hrl with hhead | ⟨c₀, hc₀, hrest⟩
              · simp [Value.resLoanId] at hhead
              · simp only [Value.childAt, Option.some.injEq] at hc₀
                subst hc₀
                exact PinOriginW.rlOn_cons.mpr (.inr ⟨_, rfl, hrl' r hrest⟩)
          | var | loan | cycle | bot | field | ifThenElse => exact hsp.elim
  | fakeMutLoan hv hv' _ _ ih | shrLoan hv hv' _ _ _ ih
  | activatedResBorrow hv hv' _ _ _ ih | activatedResLoan hv hv' _ _ _ _ ih =>
      subst hv hv'
      intro P a hvl hrb hsp hnf
      cases P with
      | nil =>
          obtain ⟨_, _, _, _, _, _, _, _, _, hr, -⟩ := hrb
          cases Read.det hr (.base rfl rfl)
      | cons e P =>
          cases e with
          | loan =>
              obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := hrb
              obtain ⟨P', hrb', hsp', hnf', hrl'⟩ := ih
                (VmlLive.child hvl (E := .loan) rfl)
                ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr.after_child rfl, hne⟩
                hsp (noFoldHidingAlong_cons_inv (e := .loan) rfl hnf)
              obtain ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f', hrN, hne'⟩ := hrb'
              refine ⟨.loan :: P',
                ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f',
                  Read.cons_iff.mpr ⟨_, rfl, hrN⟩, hne'⟩,
                hsp',
                noFoldHidingAlong_cons_of_nonAdt (e := .loan) rfl
                  (fun _ _ _ _ _ _ _ _ h => by cases h) hnf',
                fun r hrl => ?_⟩
              rcases PinOriginW.rlOn_cons.mp hrl with hhead | ⟨c₀, hc₀, hrest⟩
              · simp [Value.resLoanId] at hhead
              · simp only [Value.childAt, Option.some.injEq] at hc₀
                subst hc₀
                exact PinOriginW.rlOn_cons.mpr (.inr ⟨_, rfl, hrl' r hrest⟩)
          | var | deref | cycle | bot | field | ifThenElse => exact hsp.elim
  | resLoan hv hv' _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv hv'
      intro P a hvl hrb hsp hnf
      cases P with
      | nil =>
          obtain ⟨_, _, _, _, _, _, _, _, _, hr, -⟩ := hrb
          cases Read.det hr (.base rfl rfl)
      | cons e P =>
          cases e with
          | loan =>
              obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := hrb
              obtain ⟨P', hrb', hsp', hnf', hrl'⟩ := ih
                (VmlLive.child hvl (E := .loan) rfl)
                ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr.after_child rfl, hne⟩
                hsp (noFoldHidingAlong_cons_inv (e := .loan) rfl hnf)
              obtain ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f', hrN, hne'⟩ := hrb'
              refine ⟨.loan :: P',
                ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f',
                  Read.cons_iff.mpr ⟨_, rfl, hrN⟩, hne'⟩,
                hsp',
                noFoldHidingAlong_cons_of_nonAdt (e := .loan) rfl
                  (fun _ _ _ _ _ _ _ _ h => by cases h) hnf',
                fun r hrl => ?_⟩
              rcases PinOriginW.rlOn_cons.mp hrl with hhead | ⟨c₀, hc₀, hrest⟩
              · exact PinOriginW.rlOn_cons.mpr (.inl hhead)
              · simp only [Value.childAt, Option.some.injEq] at hc₀
                subst hc₀
                exact PinOriginW.rlOn_cons.mpr (.inr ⟨_, rfl, hrl' r hrest⟩)
          | var | deref | cycle | bot | field | ifThenElse => exact hsp.elim
  | ifThenElse hv hv' _ _ ih =>
      subst hv hv'
      intro P a hvl hrb hsp hnf
      cases P with
      | nil =>
          obtain ⟨_, _, _, _, _, _, _, _, _, hr, -⟩ := hrb
          cases Read.det hr (.base rfl rfl)
      | cons e P =>
          cases e with
          | ifThenElse =>
              obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := hrb
              obtain ⟨P', hrb', hsp', hnf', hrl'⟩ := ih
                (VmlLive.child hvl (E := .ifThenElse) rfl)
                ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr.after_child rfl, hne⟩
                hsp (noFoldHidingAlong_cons_inv (e := .ifThenElse) rfl hnf)
              obtain ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f', hrN, hne'⟩ := hrb'
              refine ⟨.ifThenElse :: P',
                ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f',
                  Read.cons_iff.mpr ⟨_, rfl, hrN⟩, hne'⟩,
                hsp',
                noFoldHidingAlong_cons_of_nonAdt (e := .ifThenElse) rfl
                  (fun _ _ _ _ _ _ _ _ h => by cases h) hnf',
                fun r hrl => ?_⟩
              rcases PinOriginW.rlOn_cons.mp hrl with hhead | ⟨c₀, hc₀, hrest⟩
              · simp [Value.resLoanId] at hhead
              · simp only [Value.childAt, Option.some.injEq] at hc₀
                subst hc₀
                exact PinOriginW.rlOn_cons.mpr (.inr ⟨_, rfl, hrl' r hrest⟩)
          | var | deref | loan | cycle | bot | field => exact hsp.elim
  | fakeMutLoanDeadLeft hv _ _ ih | shrLoanDeadLeft hv _ _ ih
  | activatedResBorrowLeft hv _ _ _ ih | activatedResLoanLeft hv _ _ _ _ ih =>
      subst hv
      intro P a hvl hrb hsp hnf
      obtain ⟨P', hrb', hsp', hnf', hrl'⟩ := ih
        (VmlLive.child hvl (E := .loan) rfl) hrb hsp hnf
      obtain ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f', hrN, hne'⟩ := hrb'
      refine ⟨.loan :: P',
        ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f', Read.cons_iff.mpr ⟨_, rfl, hrN⟩, hne'⟩,
        hsp',
        noFoldHidingAlong_cons_of_nonAdt (e := .loan) rfl
          (fun _ _ _ _ _ _ _ _ h => by cases h) hnf',
        fun r hrl => ?_⟩
      rcases PinOriginW.rlOn_cons.mp hrl with hhead | ⟨c₀, hc₀, hrest⟩
      · simp [Value.resLoanId] at hhead
      · simp only [Value.childAt, Option.some.injEq] at hc₀
        subst hc₀
        exact hrl' r hrest
  | activatedResBorrowRight hv' _ | activatedResLoanRight hv' _ _ _ _ =>
      subst hv'
      intro P a _ hrb hsp hnf
      cases P with
      | nil =>
          obtain ⟨_, _, _, _, _, _, _, _, _, hr, -⟩ := hrb
          cases Read.det hr (.base rfl rfl)
      | cons e P =>
          cases e with
          | loan =>
              obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := hrb
              exact ⟨P, ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr.after_child rfl, hne⟩,
                hsp, noFoldHidingAlong_cons_inv (e := .loan) rfl hnf,
                fun r hrl => PinOriginW.rlOn_cons.mpr (.inr ⟨_, rfl, hrl⟩)⟩
          | var | deref | cycle | bot | field | ifThenElse => exact hsp.elim
  | fakeMutLoanRight hv hv' _ ih | shrLoanRight hv hv' _ _ _ _ ih =>
      subst hv hv'
      intro P a hvl hrb hsp hnf
      cases P with
      | nil =>
          obtain ⟨_, _, _, _, _, _, _, _, _, hr, -⟩ := hrb
          cases Read.det hr (.base rfl rfl)
      | cons e P =>
          cases e with
          | loan =>
              obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := hrb
              obtain ⟨P', hrb', hsp', hnf', hrl'⟩ := ih hvl
                ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr.after_child rfl, hne⟩
                hsp (noFoldHidingAlong_cons_inv (e := .loan) rfl hnf)
              exact ⟨P', hrb', hsp', hnf',
                fun r hrl => PinOriginW.rlOn_cons.mpr (.inr ⟨_, rfl, hrl' r hrl⟩)⟩
          | var | deref | cycle | bot | field | ifThenElse => exact hsp.elim
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro P a hvl hrb hsp hnf
      cases P with
      | nil =>
          obtain ⟨_, _, _, _, _, _, _, _, _, hr, -⟩ := hrb
          cases Read.det hr (.base rfl rfl)
      | cons e P =>
          cases e with
          | field k =>
              obtain ⟨d', hd', hsp'⟩ := hsp
              obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hd'
              have hk : k < _ := hlen ▸ hk'
              obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := hrb
              have hrk : Read _ P (.resBorrow res ℓ a α τ_p τs β₀ β τ_f_0 τ_f) :=
                hr.after_child (by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk')
              obtain ⟨P', hrb', hspN, hnfN, hrlN⟩ := ih k hk
                (VmlLive.child hvl (E := .field k)
                  (by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk))
                ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hrk, hne⟩
                hsp' (noFoldHidingAlong_cons_inv (e := .field k)
                  (by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk') hnf)
              obtain ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f', hrN, hne'⟩ := hrb'
              refine ⟨.field k :: P',
                ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f',
                  Read.cons_iff.mpr ⟨_, by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk, hrN⟩, hne'⟩,
                ⟨_, List.getElem?_eq_getElem hk, hspN⟩,
                noFoldHidingAlong_cons_of_nonAdt (e := .field k)
                  (by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk)
                  (fun _ _ _ _ _ _ _ _ h => by cases h) hnfN,
                fun r hrl => ?_⟩
              rcases PinOriginW.rlOn_cons.mp hrl with hhead | ⟨c₀, hc₀, hrest⟩
              · simp [Value.resLoanId] at hhead
              · simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc₀
                subst hc₀
                exact PinOriginW.rlOn_cons.mpr (.inr ⟨_, by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk', hrlN r hrest⟩)
          | var | deref | loan | cycle | bot | ifThenElse => exact hsp.elim
  | adt hv hv' _ _ _ _ _ hη_cons _ _ _ hlen _ _ ih =>
      subst hv hv'
      intro P a hvl hrb hsp hnf
      cases P with
      | nil =>
          obtain ⟨_, _, _, _, _, _, _, _, _, hr, -⟩ := hrb
          cases Read.det hr (.base rfl rfl)
      | cons e P =>
          cases e with
          | field k =>
              obtain ⟨d', hd', hsp'⟩ := hsp
              obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hd'
              have hk : k < _ := hlen ▸ hk'
              obtain ⟨res, ℓ, α, τ_p, τs_r, β₀, β, τ_f_0, τ_f, hr, hne⟩ := hrb
              have hrk : Read _ P (.resBorrow res ℓ a α τ_p τs_r β₀ β τ_f_0 τ_f) :=
                hr.after_child (by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk')
              obtain ⟨P', hrb', hspN, hnfN, hrlN⟩ := ih k hk
                (VmlLive.child hvl (E := .field k)
                  (by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk))
                ⟨res, ℓ, α, τ_p, τs_r, β₀, β, τ_f_0, τ_f, hrk, hne⟩
                hsp' (noFoldHidingAlong_cons_inv (e := .field k)
                  (by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk') hnf)
              obtain ⟨res', ℓ', α', τ_p', τs_r', β₀', β', τ_f_0', τ_f', hrN, hne'⟩ := hrb'
              refine ⟨.field k :: P',
                ⟨res', ℓ', α', τ_p', τs_r', β₀', β', τ_f_0', τ_f',
                  Read.cons_iff.mpr ⟨_, by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk, hrN⟩, hne'⟩,
                ⟨_, List.getElem?_eq_getElem hk, hspN⟩,
                ?_,
                fun r hrl => ?_⟩
              · intro Q e' S T' n' hdr'' τs'' vs'' ηs'' ζ'' φ'' hP' hrQ η hη
                cases Q with
                | nil =>
                    cases Read.det hrQ (.base rfl rfl)
                    have hcf := (hη_cons (List.ne_nil_of_mem hη)).2
                    rw [hcf] at hnf
                    exact hnf [] (.field k) P _ _ _ _ _ _ _ _ rfl (.base rfl rfl) η hη
                | cons e₀ Q' =>
                    simp only [List.cons_append, List.cons.injEq] at hP'
                    obtain ⟨rfl, hP''⟩ := hP'
                    obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hrQ
                    simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hd
                    subst hd
                    exact hnfN Q' e' S T' n' hdr'' τs'' vs'' ηs'' ζ'' φ'' hP'' hrd η hη
              · rcases PinOriginW.rlOn_cons.mp hrl with hhead | ⟨c₀, hc₀, hrest⟩
                · simp [Value.resLoanId] at hhead
                · simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc₀
                  subst hc₀
                  exact PinOriginW.rlOn_cons.mpr (.inr ⟨_, by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk', hrlN r hrest⟩)
          | var | deref | loan | cycle | bot | ifThenElse => exact hsp.elim
  | variants hv hv' _ _ _ _ _ _ _ _ _ _ _ _ _ hlen _ ih
  | consVariants hv hv' _ _ _ _ hlen _ ih
  | variantsCons hv hv' _ _ _ hlen _ ih
  | variantsAdt hv hv' _ _ hlen _ _ _ _ _ _ _ ih =>
      subst hv hv'
      intro P a hvl hrb hsp hnf
      cases P with
      | nil =>
          obtain ⟨_, _, _, _, _, _, _, _, _, hr, -⟩ := hrb
          cases Read.det hr (.base rfl rfl)
      | cons e P =>
          cases e with
          | field k =>
              obtain ⟨d', hd', hsp'⟩ := hsp
              obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hd'
              have hk : k < _ := hlen ▸ hk'
              obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := hrb
              have hrk : Read _ P (.resBorrow res ℓ a α τ_p τs β₀ β τ_f_0 τ_f) :=
                hr.after_child (by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk')
              obtain ⟨P', hrb', hspN, hnfN, hrlN⟩ := ih k hk
                (VmlLive.child hvl (E := .field k)
                  (by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk))
                ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hrk, hne⟩
                hsp' (noFoldHidingAlong_cons_inv (e := .field k)
                  (by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk') hnf)
              obtain ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f', hrN, hne'⟩ := hrb'
              refine ⟨.field k :: P',
                ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f',
                  Read.cons_iff.mpr ⟨_, by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk, hrN⟩, hne'⟩,
                ⟨_, List.getElem?_eq_getElem hk, hspN⟩,
                noFoldHidingAlong_cons_of_nonAdt (e := .field k)
                  (by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk)
                  (fun _ _ _ _ _ _ _ _ h => by cases h) hnfN,
                fun r hrl => ?_⟩
              rcases PinOriginW.rlOn_cons.mp hrl with hhead | ⟨c₀, hc₀, hrest⟩
              · simp [Value.resLoanId] at hhead
              · simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc₀
                subst hc₀
                exact PinOriginW.rlOn_cons.mpr (.inr ⟨_, by simp only [Value.childAt]; exact List.getElem?_eq_getElem hk', hrlN r hrest⟩)
          | var | deref | loan | cycle | bot | ifThenElse => exact hsp.elim

/-- Generic preservation of `Env.RbCallReady` across a single-binding rewrite `root[W ↦ u]`
    justified by `Subtype D Δ (Env.hctx Γ Ω) Α Ω.loanSet N u` with `N.ResKept u`. -/
private theorem Env.RbCallReady.of_subtypeWrite {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Ω : Env} {i : Nat} {x : String} {root out N u : Value} {W : PathElems}
    (hrb : Env.RbCallReady Ω) (hget : Ω.bindings[i]? = some (.named x, root))
    (hrW : Read root W N) (hwW : Write root W u out)
    (hsub : Subtype D Δ (Env.hctx Γ Ω) Α Ω.loanSet N u) (hres : N.ResKept u)
    (hvl : N.VmlLive (Env.hctx Γ Ω)) (hlu : RC608.LoanUniqueIn u)
    (hH : (Ω.update i out).hidden = Ω.hidden) (hA : (Ω.update i out).anchors = Ω.anchors) :
    Env.RbCallReady (Ω.update i out) := by
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  have hC : ∀ b, Env.chain Ω b = Env.chain (Ω.update i out) b := fun b =>
    Env.chain_congr_perm (fun z => by rw [hH]) (fun p => by rw [hA]) b
  intro j y root' P a hj hb hrb' ha'
  rw [Env.curFrame_bindings_length_update] at hj
  rw [Env.bindings_update Ω i out hget] at hb
  have ha : a ∈ Ω.hidden := hH ▸ ha'
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨hxy, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    cases hxy
    by_cases hWP : W <+: P
    · obtain ⟨S, rfl⟩ := hWP
      by_cases hsp : out.FoldedSpineAlong (W ++ S)
      · right
        by_contra hnifhc
        have hspW_out : out.FoldedSpineAlong W := Value.FoldedSpineAlong.prefix_m73D hsp
        have hspW : root.FoldedSpineAlong W :=
          (Value.FoldedSpineAlong.writeAt_iff_m18 hrW hwW).mp hspW_out
        have hspS : u.FoldedSpineAlong S := Value.FoldedSpineAlong.suffix_m68D hsp hwW.readback
        have hrbS : u.RbNeAt_m402A S a := by
          obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := hrb'
          obtain ⟨m, hm, hmS⟩ := hr.split
          cases Read.det hm hwW.readback
          exact ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hmS, hne⟩
        have hnfS : NoFoldHidingAlong (fun η => η = a ∨ η ∈ (Ω.update j out).chain a) u S := by
          rw [noFoldHidingAlong_iff_not_ifhc]
          intro hiu
          apply hnifhc
          obtain ⟨Q, e, R, T, n, hdr, τs, vs, ηs, ζ, φ, hS, hrQ, hη⟩ := hiu
          exact ⟨W ++ Q, e, R, T, n, hdr, τs, vs, ηs, ζ, φ, by rw [hS, List.append_assoc],
            hwW.readback.append hrQ, hη⟩
        obtain ⟨S', hrbN, hspWN, hnfN, hrlN⟩ :=
          Subtype.rbSpineBackW (fun η => η = a ∨ η ∈ (Ω.update j out).chain a) hsub hvl hrbS
            hspS.toW hnfS
        have hspN : N.FoldedSpineAlong S' :=
          hspWN.toAlong fun r hrl hmF =>
            RC608.rlT_disjoint hlu (hspS.rlT_of_rlOn (hrlN r hrl)) (hres r hmF)
        have hrbRoot : root.RbNeAt_m402A (W ++ S') a := by
          obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := hrbN
          exact ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hrW.append hr, hne⟩
        have hspRoot : root.FoldedSpineAlong (W ++ S') :=
          (Value.FoldedSpineAlong.append_iff_tuD hrW).mpr ⟨hspW, hspN⟩
        rcases hrb j x root (W ++ S') a hj hget hrbRoot ha with hns | hifhc
        · exact hns hspRoot
        · apply hnifhc
          obtain ⟨Q, e, R, T, n, hdr, τs, vs, ηs, ζ, φ, hP', hrQ, hη⟩ := hifhc
          have hη' : a ∈ ηs ∨ ∃ η ∈ ηs, η ∈ (Ω.update j out).chain a := by
            simpa only [← hC a] using hη
          have hηw : ∃ η ∈ ηs, η = a ∨ η ∈ (Ω.update j out).chain a := by
            rcases hη' with haη | ⟨η, hηm, hc⟩
            · exact ⟨a, haη, .inl rfl⟩
            · exact ⟨η, hηm, .inr hc⟩
          obtain ⟨η, hηm, hηH⟩ := hηw
          rcases List.append_eq_append_iff.mp hP' with ⟨Z, rfl, hZ⟩ | ⟨Z, hW_eq, hZ⟩
          · /- `Q` is at or below `W` (`Q = W ++ Z`): contradicts `hnfN` -/
            obtain ⟨m, hm, hmZ⟩ := hrQ.split
            cases Read.det hm hrW
            exact (hnfN Z e R T n hdr τs vs ηs ζ φ hZ hmZ η hηm hηH).elim
          · /- `Q` is strictly above `W` (`W = Q ++ Z` with `Z ≠ []`): same fold in `out` -/
            cases Z with
            | nil =>
                simp only [List.append_nil] at hW_eq
                subst hW_eq
                cases Read.det hrQ hrW
                exact (hnfN [] e R T n hdr τs vs ηs ζ φ (by simpa using hZ.symm) (.base rfl rfl)
                  η hηm hηH).elim
            | cons e' Z' =>
                have hif_W : root.InsideFoldedHidingAlong W η :=
                  ⟨Q, e', Z', T, n, hdr, τs, vs, ηs, ζ, φ, hW_eq, hrQ, hηm⟩
                have hif_out := RC608.write_insideFoldedHidingAlong_above (R := S) hwW hif_W
                obtain ⟨Q', e'', R', T', n', hdr', τs', vs', ηs', ζ', φ', hEq, hrQ', hmem'⟩ :=
                  hif_out
                refine ⟨Q', e'', R', T', n', hdr', τs', vs', ηs', ζ', φ', hEq, hrQ', ?_⟩
                rcases hηH with rfl | hc
                · exact .inl hmem'
                · exact .inr ⟨η, hmem', hc⟩
      · exact .inl hsp
    · have hs₀ : root.RbNeAt_m402A P a :=
        Value.RbNeAt_m402A.write hrb' (Write.reverse_tuD hwW hrW) hWP
      rcases Value.synLanded_write_m354A hwW hrW hWP (hrb j x root P a hj hget hs₀ ha) with
        h1 | h3
      · exact .inl h1
      · exact .inr (h3.of_chain_m354A fun b => (hC b).subset)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    rcases hrb j y root' P a hj hb hrb' ha with h1 | h3
    · exact .inl h1
    · exact .inr (h3.of_chain_m354A fun b => (hC b).subset)

/-- Generic preservation of `Env.RbCallReady` across a VML wrap `root[W ↦ VML(ρ, ρ, N, τ_N, [])]`:
    no path below `W` lies on a folded spine, and paths not below `W` transport via
    `Value.synLanded_write_m354A`. -/
private theorem Env.RbCallReady.of_vmlWrap {Ω : Env} {i : Nat} {x : String}
    {root out N : Value} {W : PathElems} {ρ : Lifetime} {τ_N : BC.Ty}
    (hrb : Env.RbCallReady Ω) (hget : Ω.bindings[i]? = some (.named x, root))
    (hrW : Read root W N) (hwW : Write root W (.virtualMutLoan ρ ρ N τ_N []) out)
    (hH : (Ω.update i out).hidden = Ω.hidden) (hA : (Ω.update i out).anchors = Ω.anchors) :
    Env.RbCallReady (Ω.update i out) := by
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  have hC : ∀ b, Env.chain Ω b = Env.chain (Ω.update i out) b := fun b =>
    Env.chain_congr_perm (fun z => by rw [hH]) (fun p => by rw [hA]) b
  intro j y root' P a hj hb hrb' ha'
  rw [Env.curFrame_bindings_length_update] at hj
  rw [Env.bindings_update Ω i out hget] at hb
  have ha : a ∈ Ω.hidden := hH ▸ ha'
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨hxy, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    cases hxy
    by_cases hWP : W <+: P
    · obtain ⟨S, rfl⟩ := hWP
      left
      intro hsp
      have hspS := Value.FoldedSpineAlong.suffix_m68D hsp hwW.readback
      cases S with
      | nil =>
          obtain ⟨_, _, _, _, _, _, _, _, _, hr, -⟩ := hrb'
          cases Read.det (by simpa using hr) hwW.readback
      | cons e S' =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact hspS.elim
    · have hs₀ : root.RbNeAt_m402A P a :=
        Value.RbNeAt_m402A.write hrb' (Write.reverse_tuD hwW hrW) hWP
      rcases Value.synLanded_write_m354A hwW hrW hWP (hrb j x root P a hj hget hs₀ ha) with
        h1 | h3
      · exact .inl h1
      · exact .inr (h3.of_chain_m354A fun b => (hC b).subset)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    rcases hrb j y root' P a hj hb hrb' ha with h1 | h3
    · exact .inl h1
    · exact .inr (h3.of_chain_m354A fun b => (hC b).subset)

private theorem Env.RbCallReady.of_foldFieldRewriteAt {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N u : Value} {Ω Ω' : Env} (hs : Env.RealState_m68D D Δ Γ Ω)
    (hs' : Env.RealState_m68D D Δ Γ Ω') (hrel : Env.RealRel_m68D Ω Ω')
    (hrb : Env.RbCallReady Ω) (h : Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω')
    (hres : N.ResKept u) : Env.RbCallReady Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, _, hrK,
    hwK, _, hrN, hwN, hsub, _, _, _, rfl⟩ := h
  have hW : Write root (Q ++ .field k :: P) u out :=
    Write.append hrK (Write.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwN) hwK
  have hR : Read root (Q ++ .field k :: P) N :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩)
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hvl : N.VmlLive (Env.hctx Γ Ω) :=
    VmlLive.of_allValidLifetimes
      (hs.1.allLive_read_hctx (EnvRead.base (π := ⟨i, Q ++ .field k :: P⟩) hl hR))
  have hl' : (Ω.update i out).lookup i = some out := Env.lookup_update_self hl
  have hlu : RC608.LoanUniqueIn u :=
    RC608.LoanUniqueIn.of_envRead hs'.1.toWellFormed
      (EnvRead.base (π := ⟨i, Q ++ .field k :: P⟩) hl' hW.readback)
  exact hrb.of_subtypeWrite hget hR hW hsub hres hvl hlu hrel.2.1 hrel.2.2.1

/-- **Preservation of `Env.RbCallReady` by every step of `Env.RealStepClass_m75D`** (so
    `callRealizeA11_m394B` carries `Env.RbCallReady` in its side invariant `I`). -/
theorem Env.RealStepClass_m75D.rbCallReady {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.RealStepClass_m75D D Δ Γ Ω Ω')
    (hrb : Env.RbCallReady Ω) : Env.RbCallReady Ω' := by
  obtain ⟨-, hs', hrel⟩ := h.realStep hs
  cases h with
  | dr h _ =>
      obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, hf⟩ := h
      exact hrb.of_foldFieldRewriteAt hs hs' hrel hf.toAt_m109C fun r hr => by
        simpa [Value.resFalseLoans] using hr
  | dres h _ =>
      obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, hf⟩ := h
      exact hrb.of_foldFieldRewriteAt hs hs' hrel hf.toAt_m109C fun r hr => by
        simp only [Value.resFalseLoans, Bool.false_eq_true, ↓reduceIte, List.nil_append,
          List.mem_append] at hr ⊢
        exact .inr hr
  | arl h _ =>
      obtain ⟨N, α', τ_p', τ_c', β', X, hf⟩ := h
      exact hrb.of_foldFieldRewriteAt hs hs' hrel hf.toAt_m109C fun r hr => by
        simpa [Value.resFalseLoans] using hr
  | wrapV h _ =>
      obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N,
        _, hget, _, hrK, hwK, _, _, hrN, hwN, _, _, _, _, _, _, _, _, rfl⟩ := h
      have hW : Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N τ_N []) out :=
        Write.append hrK (Write.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwN) hwK
      have hR : Read root (Q ++ .field k :: P) N :=
        hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩)
      exact hrb.of_vmlWrap hget hR hW hrel.2.1 hrel.2.2.1
  | wrapEC h _ =>
      obtain ⟨i, _, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N,
        _, _, hget, _, hrK, hwK, _, _, hrN, hwN, _, _, _, _, _, _, _, _, rfl⟩ := h
      have hW : Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N τ_N []) out :=
        Write.append hrK (Write.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwN) hwK
      have hR : Read root (Q ++ .field k :: P) N :=
        hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩)
      exact hrb.of_vmlWrap hget hR hW hrel.2.1 hrel.2.2.1
  | rewriteK hf _ _ hres _ _ =>
      exact hrb.of_foldFieldRewriteAt hs hs' hrel hf.toAt_m109C hres
  | rewriteAt hf _ hres _ _ =>
      exact hrb.of_foldFieldRewriteAt hs hs' hrel hf hres
  | toBCRewrite hf _ hres _ _ =>
      obtain ⟨i, x, root, out, Q, N, u, P, _, hget, _, hrN, hwN, _, hrN₀, hwN₀, _, _, hsub,
        _, _, rfl⟩ := hf
      have hresNu : N.ResKept u := hwN₀.resKept_of fun r hr' => by
        obtain rfl := hr'.det hrN₀
        exact hres
      have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
      have hvl : N.VmlLive (Env.hctx Γ Ω) :=
        VmlLive.of_allValidLifetimes
          (hs.1.allLive_read_hctx (EnvRead.base (π := ⟨i, Q⟩) hl hrN))
      have hl' : (Ω.update i out).lookup i = some out := Env.lookup_update_self hl
      have hlu : RC608.LoanUniqueIn u :=
        RC608.LoanUniqueIn.of_envRead hs'.1.toWellFormed (EnvRead.base (π := ⟨i, Q⟩) hl' hwN.readback)
      exact hrb.of_subtypeWrite hget hrN hwN hsub hresNu hvl hlu hrel.2.1 hrel.2.2.1

end BorrowCheck.LLBCA

end
