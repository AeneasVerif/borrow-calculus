/-
  BorrowCheck.BC.Proofs.Transitivity.NoDeclSub —
  **every reachable chain holds no `Gen.declSub` element.**

  Promoted out of `Scratch/Coverage.lean` (§72, §71.4) so that the fact is
  *load-bearing*: a `Scratch/` module is outside `BorrowCheck.BC`'s import
  closure, so nothing downstream could use it there.

  The statement matters because a residue enumeration over *shape-compatible*
  covariant classes finds survivors — and every one of them is a `Gen.declSub`
  at a block head.  `composeFuel` takes `hr : c.Reachable`, and
  `NoDeclSub.reachable_allUses_noDeclSub_uncond` says a reachable chain never
  holds a `declSub`.  So those classes are outside its domain.

  ⚠ `GenChain.Reachable` is an **over-approximation** of the chains the
  construction reaches.  That is the sound direction here: it is a *superset*,
  and even the superset excludes `declSub`.

  ⚠ This module is the **minimal cone** of that theorem, measured
  (95 declarations), not the whole of `Coverage.lean`.  It deliberately sits
  **upstream of `SubtypeTCompose`** — the cone needs nothing from it — so the
  construction may eventually consume it.  It is placed in its own namespace
  `BorrowCheck.BC.NoDeclSub`, disjoint from `BorrowCheck.BC.Coverage`, so that
  promoting it collides with no live declaration and `Scratch/Coverage.lean`
  needs no edit.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTReachable
import BorrowCheck.BC.Proofs.Transitivity.Step.Normalise
import BorrowCheck.BC.Proofs.Transitivity.Step.Adt
import BorrowCheck.BC.Proofs.Transitivity.Step.Loans
import BorrowCheck.BC.Proofs.Transitivity.Step.Shapes
import BorrowCheck.BC.Proofs.Transitivity.Step.Forget
import BorrowCheck.BC.Proofs.Transitivity.GenNodes
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTVariance

namespace BorrowCheck.BC
namespace NoDeclSub

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}


/-- The constructor set the whole argument runs at: everything but `declSub`. -/
abbrev NDS : GenKinds := GenKinds.noDeclSub

/-- The endpoint cast keeps the element's constructors. -/
theorem castEnds_uses {p : Variance} {x x' y y' : Value} (hx : x = x')
    (hy : y = y') (g : Gen D Δ Γ p x y) {S : GenKinds} (h : g.Uses S) :
    (Gen.castEnds hx hy g).1.Uses S := by
  subst hx; subst hy; exact h

/-- The chain endpoint cast keeps the chain's constructors. -/
theorem castStart_allUses {p : Variance} {x y b : Value} (h : x = y)
    (c : GenChain D Δ Γ p y b) {S : GenKinds} (hc : c.AllUses S) :
    (GenChain.castStart h c).1.AllUses S := by
  subst h; exact hc

/-- `Gen.baseBox` produces a `base` element. -/
theorem baseBox_uses {p : Variance} {a b τ τ' : Value}
    (h : SubtypeVT D Δ Γ p a b) (ha : a = .box τ) (hb : b = .box τ')
    (hnr : h.isReflB = false) {S : GenKinds} :
    (Gen.baseBox h ha hb hnr).1.Uses S := by
  subst ha; subst hb; exact trivial

/-- `Gen.baseBoxLe` produces a `base` element. -/
theorem baseBoxLe_uses {p : Variance} {a b τ τ' : Value}
    (h : SubtypeVT D Δ Γ p a b) (ha : a = .box τ) (hb : b = .box τ')
    {S : GenKinds} : (Gen.baseBoxLe h ha hb).1.Uses S := by
  subst ha; subst hb; exact trivial

/-- **The narrow box descent preserves the invariant.** -/
theorem asBox?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses NDS) :
    ∀ w ∈ g.asBox? hnr, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h =>
      simp only [Gen.asBox?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact baseBox_uses h v.2.2.1.down v.2.2.2.down
            (Gen.isReflB_of_isRefl?_none hnr)
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | box σ₀ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asBox?] at hw
          injection hw with hw'
          subst hw'
          exact trivial
      | _ => simp [Gen.asBox?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip g₀ => simp [Gen.asBox?] at hw
  | both g₀ g₁ => simp [Gen.asBox?] at hw

/-- **The non-strict box descent preserves the invariant.** -/
theorem asBoxLe?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) : ∀ w ∈ g.asBoxLe?, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h =>
      simp only [Gen.asBoxLe?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact baseBoxLe_uses h v.2.2.1.down v.2.2.2.down
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | box σ₀ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asBoxLe?] at hw
          injection hw with hw'
          subst hw'
          exact trivial
      | _ => simp [Gen.asBoxLe?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip g₀ => simp [Gen.asBoxLe?] at hw
  | both g₀ g₁ => simp [Gen.asBoxLe?] at hw

/-- **The box descent through one `flip` preserves the invariant.** -/
theorem asBoxF?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses NDS) :
    ∀ w ∈ g.asBoxF? hnr, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | flip g₀ =>
      simp only [Gen.asBoxF?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact ⟨trivial, asBox?_uses g₀ (Gen.isRefl?_of_flip_eq_none hnr)
            hd.2 v (Option.mem_def.mpr hv)⟩
  | base h => exact asBox?_uses _ hnr hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asBox?_uses _ hnr hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | both _ _ => exact asBox?_uses _ hnr hd w hw

/-- **The non-strict box descent through one `flip` preserves the invariant.** -/
theorem asBoxLeF?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) : ∀ w ∈ g.asBoxLeF?, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | flip g₀ =>
      simp only [Gen.asBoxLeF?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact ⟨trivial, asBoxLe?_uses g₀ hd.2 v (Option.mem_def.mpr hv)⟩
  | base h => exact asBoxLe?_uses _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asBoxLe?_uses _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | both _ _ => exact asBoxLe?_uses _ hd w hw

/-- **The full box element view preserves the invariant** — through one `flip`
    under one `Gen.both`. -/
theorem asBoxB?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses NDS) :
    ∀ w ∈ g.asBoxB? hnr, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | both g₀ g₁ =>
      simp only [Gen.asBoxB?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine ⟨trivial, ?_, ?_⟩
          · exact asBoxF?_uses g₀ (Gen.isRefl?_of_both_eq_none hnr) hd.2.1 u
              (Option.mem_def.mpr hu)
          · exact castEnds_uses _ _ _
              (asBoxLeF?_uses g₁ hd.2.2 v (Option.mem_def.mpr hv))
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
  | base h => exact asBoxF?_uses _ hnr hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asBoxF?_uses _ hnr hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => exact asBoxF?_uses _ hnr hd w hw

/-- **The box chain descent preserves the invariant.** -/
theorem chain_asBox?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) → c.AllUses NDS →
    ∀ v ∈ c.asBox? hnr, v.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hnr, hd, v, hv => by
      simp only [GenChain.asBox?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asBoxB?_uses g hnr hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hnr, hd, v, hv => by
      simp only [GenChain.asBox?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asBoxB?_uses g hnr.1 hd.1 u (Option.mem_def.mpr hu), ?_⟩
          exact castStart_allUses _ _
            (chain_asBox?_uses c hnr.2 hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

/-- The plain endpoint cast keeps the element's constructors. -/
theorem cast_uses {p : Variance} {x x' y y' : Value} (hx : x = x')
    (hy : y = y') (g : Gen D Δ Γ p x y) {S : GenKinds} (h : g.Uses S) :
    (Gen.cast hx hy g).1.Uses S := by
  subst hx; subst hy; exact h

/-- The family cast keeps every member's constructors. -/
theorem castFam_uses {p : Variance} {xs xs' ys ys' : List Value}
    (hx : xs = xs') (hy : ys = ys')
    (gs : ∀ i (hi : i < xs.length) (hi' : i < ys.length), Gen D Δ Γ p xs[i] ys[i])
    {S : GenKinds} (h : ∀ i hi hi', (gs i hi hi').Uses S) :
    ∀ i hi hi', ((Gen.castFam hx hy gs).1 i hi hi').Uses S := by
  subst hx; subst hy; exact h

/-- `Gen.baseTuple` produces `base` components. -/
theorem baseTuple_uses {p : Variance} {a b : Value} {σs σs' : List Value}
    (h : SubtypeVT D Δ Γ p a b) (ha : a = .tuple σs) (hb : b = .tuple σs')
    (hnr : h.isReflB = false) {S : GenKinds} :
    ∀ i hi hi', ((Gen.baseTuple h ha hb hnr).2.1 i hi hi').Uses S := by
  subst ha; subst hb; exact fun _ _ _ => trivial

/-- `Gen.baseTupleLe` produces `base` components. -/
theorem baseTupleLe_uses {p : Variance} {a b : Value} {σs σs' : List Value}
    (h : SubtypeVT D Δ Γ p a b) (ha : a = .tuple σs) (hb : b = .tuple σs')
    {S : GenKinds} :
    ∀ i hi hi', ((Gen.baseTupleLe h ha hb).2.1 i hi hi').Uses S := by
  subst ha; subst hb; exact fun _ _ _ => trivial

/-- **The narrow tuple descent preserves the invariant.** -/
theorem asTuple?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses NDS) :
    ∀ w ∈ g.asTuple? hnr, ∀ i hi hi', (w.2.2.2.2.2.1 i hi hi').Uses NDS := by
  intro w hw
  cases g with
  | base h =>
      simp only [Gen.asTuple?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact baseTuple_uses h v.2.2.1.down v.2.2.2.down
            (Gen.isReflB_of_isRefl?_none hnr)
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | tuple σs₀ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asTuple?] at hw
          injection hw with hw'
          subst hw'
          exact fun i hi hi' => cast_uses _ _ _ trivial
      | _ => simp [Gen.asTuple?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip g₀ => simp [Gen.asTuple?] at hw
  | both g₀ g₁ => simp [Gen.asTuple?] at hw

/-- **The non-strict tuple descent preserves the invariant.** -/
theorem asTupleLe?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asTupleLe?, ∀ i hi hi', (w.2.2.2.2.2.1 i hi hi').Uses NDS := by
  intro w hw
  cases g with
  | base h =>
      simp only [Gen.asTupleLe?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact baseTupleLe_uses h v.2.2.1.down v.2.2.2.down
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | tuple σs₀ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asTupleLe?] at hw
          injection hw with hw'
          subst hw'
          exact fun i hi hi' => cast_uses _ _ _ trivial
      | _ => simp [Gen.asTupleLe?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip g₀ => simp [Gen.asTupleLe?] at hw
  | both g₀ g₁ => simp [Gen.asTupleLe?] at hw

/-- **The tuple descent through one `flip` preserves the invariant.** -/
theorem asTupleF?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses NDS) :
    ∀ w ∈ g.asTupleF? hnr, ∀ i hi hi', (w.2.2.2.2.2.1 i hi hi').Uses NDS := by
  intro w hw
  cases g with
  | flip g₀ =>
      simp only [Gen.asTupleF?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact fun i hi hi' => ⟨trivial, asTuple?_uses g₀
            (Gen.isRefl?_of_flip_eq_none hnr) hd.2 v (Option.mem_def.mpr hv)
            i hi' hi⟩
  | base h => exact asTuple?_uses _ hnr hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asTuple?_uses _ hnr hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | both _ _ => exact asTuple?_uses _ hnr hd w hw

/-- **The non-strict tuple descent through one `flip`.** -/
theorem asTupleLeF?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asTupleLeF?, ∀ i hi hi', (w.2.2.2.2.2.1 i hi hi').Uses NDS := by
  intro w hw
  cases g with
  | flip g₀ =>
      simp only [Gen.asTupleLeF?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact fun i hi hi' => ⟨trivial, asTupleLe?_uses g₀ hd.2 v
            (Option.mem_def.mpr hv) i hi' hi⟩
  | base h => exact asTupleLe?_uses _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asTupleLe?_uses _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | both _ _ => exact asTupleLe?_uses _ hd w hw

/-- **The full tuple element view preserves the invariant.** -/
theorem asTupleB?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) (hd : g.Uses NDS) :
    ∀ w ∈ g.asTupleB? hnr, ∀ i hi hi', (w.2.2.2.2.2.1 i hi hi').Uses NDS := by
  intro w hw
  cases g with
  | both g₀ g₁ =>
      simp only [Gen.asTupleB?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine fun i hi hi' => ⟨trivial, ?_, ?_⟩
          · exact asTupleF?_uses g₀ (Gen.isRefl?_of_both_eq_none hnr) hd.2.1 u
              (Option.mem_def.mpr hu) i hi hi'
          · exact castFam_uses _ _ _
              (asTupleLeF?_uses g₁ hd.2.2 v (Option.mem_def.mpr hv)) i hi' hi
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
  | base h => exact asTupleF?_uses _ hnr hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asTupleF?_uses _ hnr hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => exact asTupleF?_uses _ hnr hd w hw

/-- The chained component families keep their constructors. -/
theorem consTupleAux_allUses {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (c : GenChain D Δ Γ p m b)
    {σs σm σm' σs' : List Value} (hmm : σm = σm')
    (hlen₁ : σs.length = σm.length) (hlen₂ : σm'.length = σs'.length)
    (gs : ∀ i (hi : i < σs.length) (hi' : i < σm.length), Gen D Δ Γ p σs[i] σm[i])
    (hgs) (cs : ∀ i (hi : i < σm'.length) (hi' : i < σs'.length),
      GenChain D Δ Γ p σm'[i] σs'[i]) (hcs) {S : GenKinds}
    (hg : ∀ i hi hi', (gs i hi hi').Uses S)
    (hc : ∀ i hi hi', (cs i hi hi').AllUses S) :
    ∀ i hi hi',
      ((GenChain.consTupleAux g c hmm hlen₁ hlen₂ gs hgs cs hcs).1
        i hi hi').AllUses S := by
  subst hmm
  exact fun i hi hi' => ⟨hg i hi _, hc i _ hi'⟩

/-- **The tuple chain descent preserves the invariant.** -/
theorem chain_asTuple?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) → c.AllUses NDS →
    ∀ v ∈ c.asTuple? hnr, ∀ i hi hi', (v.2.2.2.2.2.1 i hi hi').AllUses NDS
  | _, _, .single g, hnr, hd, v, hv => by
      simp only [GenChain.asTuple?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact fun i hi hi' =>
            asTupleB?_uses g hnr hd u (Option.mem_def.mpr hu) i hi hi'
  | _, _, .cons g c, hnr, hd, v, hv => by
      simp only [GenChain.asTuple?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          have hmm : u.2.1 = t.1 := by
            have h := (u.2.2.2.1.down).symm.trans t.2.2.1.down
            injection h
          exact consTupleAux_allUses g c hmm u.2.2.2.2.1 t.2.2.2.2.1
            u.2.2.2.2.2.1 u.2.2.2.2.2.2 t.2.2.2.2.2.1 t.2.2.2.2.2.2
            (asTupleB?_uses g hnr.1 hd.1 u (Option.mem_def.mpr hu))
            (chain_asTuple?_uses c hnr.2 hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

/-- The chain left-endpoint cast keeps the chain's constructors. -/
theorem castLeft_allUses {p : Variance} {x x' y : Value} (hx : x = x')
    (c : GenChain D Δ Γ p x y) {S : GenKinds} (hc : c.AllUses S) :
    (GenChain.castLeft hx c).1.AllUses S := by
  subst hx; exact hc

/-- **The narrow mutable-loan descent preserves the invariant** — it fires only
    on a `base`, and produces a `base`. -/
theorem asMutLoan?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutLoan?, w.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h =>
      rw [Option.mem_def] at hw
      simp only [Gen.asMutLoan?] at hw
      rcases hh : h.descMutLoan? with _ | v
      · rw [hh] at hw; exact absurd hw (by simp)
      · rw [hh] at hw
        injection hw with hw'
        subst hw'
        exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [Gen.asMutLoan?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => simp [Gen.asMutLoan?] at hw
  | both _ _ => simp [Gen.asMutLoan?] at hw

/-- **The mutable-loan descent with blocks preserves the invariant.** -/
theorem asMutLoanBlk?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutLoanBlk?, w.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h => exact asMutLoan?_uses _ hd w hw
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | mutLoan α₀ σ₀ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asMutLoanBlk?] at hw
          injection hw with hw'
          subst hw'
          exact trivial
      | _ => simp [Gen.asMutLoanBlk?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => simp [Gen.asMutLoanBlk?] at hw
  | both _ _ => simp [Gen.asMutLoanBlk?] at hw

/-- **…and through one `flip`.** -/
theorem asMutLoanF?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutLoanF?, w.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | flip g₀ =>
      simp only [Gen.asMutLoanF?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact ⟨trivial, asMutLoanBlk?_uses g₀ hd.2 v (Option.mem_def.mpr hv)⟩
  | base _ => exact asMutLoanBlk?_uses _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asMutLoanBlk?_uses _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | both _ _ => exact asMutLoanBlk?_uses _ hd w hw

/-- **…and under one `Gen.both`.** -/
theorem asMutLoanB?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutLoanB?, w.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | both g₀ g₁ =>
      simp only [Gen.asMutLoanB?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine ⟨trivial, ?_, ?_⟩
          · exact asMutLoanF?_uses g₀ hd.2.1 u (Option.mem_def.mpr hu)
          · exact castEnds_uses _ _ _
              (asMutLoanF?_uses g₁ hd.2.2 v (Option.mem_def.mpr hv))
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
  | base _ => exact asMutLoanF?_uses _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asMutLoanF?_uses _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => exact asMutLoanF?_uses _ hd w hw

/-- **The mutable-loan chain descent preserves the invariant.** -/
theorem chain_asMutLoan?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutLoan?, v.2.2.2.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutLoan?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutLoanB?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asMutLoan?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asMutLoanB?_uses g hd.1 u (Option.mem_def.mpr hu), ?_⟩
          exact castLeft_allUses _ _
            (chain_asMutLoan?_uses c hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

theorem asShrLoan?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asShrLoan?, w.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h =>
      rw [Option.mem_def] at hw
      simp only [Gen.asShrLoan?] at hw
      rcases hh : h.descShrLoan? with _ | v
      · rw [hh] at hw; exact absurd hw (by simp)
      · rw [hh] at hw
        injection hw with hw'
        subst hw'
        exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => simp [Gen.asShrLoan?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => simp [Gen.asShrLoan?] at hw
  | both _ _ => simp [Gen.asShrLoan?] at hw

theorem asShrLoanBlk?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asShrLoanBlk?, w.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h => exact asShrLoan?_uses _ hd w hw
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | shrLoan α₀ σ₀ =>
          rw [Option.mem_def] at hw
          simp only [Gen.asShrLoanBlk?] at hw
          injection hw with hw'
          subst hw'
          exact trivial
      | _ => simp [Gen.asShrLoanBlk?] at hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => simp [Gen.asShrLoanBlk?] at hw
  | both _ _ => simp [Gen.asShrLoanBlk?] at hw

theorem asShrLoanF?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asShrLoanF?, w.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | flip g₀ =>
      simp only [Gen.asShrLoanF?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ v hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact ⟨trivial, asShrLoanBlk?_uses g₀ hd.2 v (Option.mem_def.mpr hv)⟩
  | base _ => exact asShrLoanBlk?_uses _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asShrLoanBlk?_uses _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | both _ _ => exact asShrLoanBlk?_uses _ hd w hw

theorem asShrLoanB?_uses {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hd : g.Uses NDS) :
    ∀ w ∈ g.asShrLoanB?, w.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | both g₀ g₁ =>
      simp only [Gen.asShrLoanB?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine ⟨trivial, ?_, ?_⟩
          · exact asShrLoanF?_uses g₀ hd.2.1 u (Option.mem_def.mpr hu)
          · exact castEnds_uses _ _ _
              (asShrLoanF?_uses g₁ hd.2.2 v (Option.mem_def.mpr hv))
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
  | base _ => exact asShrLoanF?_uses _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asShrLoanF?_uses _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => exact asShrLoanF?_uses _ hd w hw

theorem chain_asShrLoan?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asShrLoan?, v.2.2.2.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asShrLoan?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asShrLoanB?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asShrLoan?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asShrLoanB?_uses g hd.1 u (Option.mem_def.mpr hu), ?_⟩
          exact castLeft_allUses _ _
            (chain_asShrLoan?_uses c hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

theorem asMutBorrow?_uses_promise {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutBorrow?, w.2.2.2.2.2.2.2.2.2.1.1.Uses NDS := by
  intro w hw
  cases g with
  | base h =>
      obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw
      subst hw'
      exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutBorrow? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ =>
      rw [show Gen.asMutBorrow? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | both _ _ =>
      rw [show Gen.asMutBorrow? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)

theorem asMutBorrow?_uses_current {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutBorrow?, w.2.2.2.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h =>
      obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw
      subst hw'
      exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutBorrow? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ =>
      rw [show Gen.asMutBorrow? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | both _ _ =>
      rw [show Gen.asMutBorrow? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)

theorem asMutBorrowB?_uses_promise {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutBorrowB?, w.2.2.2.2.2.2.2.2.2.1.1.Uses NDS := by
  intro w hw
  cases g with
  | both g₀ g₁ =>
      simp only [Gen.asMutBorrowB?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine ⟨trivial, ⟨trivial, ?_⟩, ⟨trivial, ?_⟩⟩
          · exact castEnds_uses _ _ _
              (asMutBorrow?_uses_promise g₁ hd.2.2 v (Option.mem_def.mpr hv))
          · exact asMutBorrow?_uses_promise g₀ hd.2.1 u (Option.mem_def.mpr hu)
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
  | base _ => exact asMutBorrow?_uses_promise _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asMutBorrow?_uses_promise _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip g₀ =>
      -- ⚠ `asMutBorrowB?` on a `flip` now routes through `Gen.asMutBorrowF?`,
      -- which rebuilds both children under a `Gen.flip`.
      simp only [Gen.asMutBorrowB?, Gen.asMutBorrowF?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ u hu =>
          rw [Option.mem_def, Option.some.injEq] at hw
          subst hw
          exact ⟨trivial,
            asMutBorrow?_uses_promise g₀ hd.2 u (Option.mem_def.mpr hu)⟩

theorem asMutBorrowB?_uses_current {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutBorrowB?, w.2.2.2.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | both g₀ g₁ =>
      simp only [Gen.asMutBorrowB?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine ⟨trivial, ?_, ?_⟩
          · exact asMutBorrow?_uses_current g₀ hd.2.1 u (Option.mem_def.mpr hu)
          · exact castEnds_uses _ _ _
              (asMutBorrow?_uses_current g₁ hd.2.2 v (Option.mem_def.mpr hv))
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
  | base _ => exact asMutBorrow?_uses_current _ hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asMutBorrow?_uses_current _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip g₀ =>
      simp only [Gen.asMutBorrowB?, Gen.asMutBorrowF?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ u hu =>
          rw [Option.mem_def, Option.some.injEq] at hw
          subst hw
          exact ⟨trivial,
            asMutBorrow?_uses_current g₀ hd.2 u (Option.mem_def.mpr hu)⟩

theorem chain_asMutBorrow?_uses_promise {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutBorrow?, v.2.2.2.2.2.2.2.2.2.1.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutBorrow?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutBorrowB?_uses_promise g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asMutBorrow?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asMutBorrowB?_uses_promise g hd.1 u (Option.mem_def.mpr hu), ?_⟩
          exact castLeft_allUses _ _
            (chain_asMutBorrow?_uses_promise c hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

theorem chain_asMutBorrow?_uses_current {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutBorrow?, v.2.2.2.2.2.2.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutBorrow?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutBorrowB?_uses_current g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asMutBorrow?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asMutBorrowB?_uses_current g hd.1 u (Option.mem_def.mpr hu), ?_⟩
          exact castLeft_allUses _ _
            (chain_asMutBorrow?_uses_current c hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

/-- **`AllUses` distributes over `GenChain.append`.**  The short induction §114.4
    named as missing. -/
theorem allUses_append {p : Variance} {S : GenKinds} :
    ∀ {a b d : Value} (s : GenChain D Δ Γ p a b) (t : GenChain D Δ Γ p b d),
      s.AllUses S → t.AllUses S → (s.append t).AllUses S
  | _, _, _, .single _, _, hs, ht => ⟨hs, ht⟩
  | _, _, _, .cons _ s, t, hs, ht => ⟨hs.1, allUses_append s t hs.2 ht⟩

theorem allUses_left_of_append {p : Variance} {S : GenKinds} :
    ∀ {a b d : Value} (s : GenChain D Δ Γ p a b)
      (t : GenChain D Δ Γ p b d),
      (s.append t).AllUses S → s.AllUses S
  | _, _, _, .single _, _, h => h.1
  | _, _, _, .cons _ s, t, h =>
      ⟨h.1, allUses_left_of_append s t h.2⟩

theorem allUses_right_of_append {p : Variance} {S : GenKinds} :
    ∀ {a b d : Value} (s : GenChain D Δ Γ p a b)
      (t : GenChain D Δ Γ p b d),
      (s.append t).AllUses S → t.AllUses S
  | _, _, _, .single _, _, h => h.2
  | _, _, _, .cons _ s, t, h => allUses_right_of_append s t h.2

/-- ⚠ **The `F`-side block view's promise half preserves `NDS`.**  Five arms:
    the `subst` block over a `.mutBorrow` builds a `Gen.subst` child, so its
    `Uses NDS` is the parent's own `NDS.subst`; `base`/`both` delegate through
    the `.map` to `asMutBorrowB?_uses_promise`; `declSub` is excluded by `hd` and
    `flip` answers `none`. -/
theorem asMutBorrowBlkF?_uses_promise {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutBorrowBlkF?, w.2.2.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | mutBorrow β₀ σp σc =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact hd
      | lit _ => exact absurd hw (Option.not_mem_none w)
      | var _ => exact absurd hw (Option.not_mem_none w)
      | tuple _ => exact absurd hw (Option.not_mem_none w)
      | mutLoan _ _ => exact absurd hw (Option.not_mem_none w)
      | shrBorrow _ _ => exact absurd hw (Option.not_mem_none w)
      | shrLoan _ _ => exact absurd hw (Option.not_mem_none w)
      | box _ => exact absurd hw (Option.not_mem_none w)
      | adt _ _ _ => exact absurd hw (Option.not_mem_none w)
      | cons _ _ _ _ _ => exact absurd hw (Option.not_mem_none w)
      | bot _ => exact absurd hw (Option.not_mem_none w)
  | base h =>
      simp only [Gen.asMutBorrowBlkF?, Option.mem_def,
        Option.map_eq_some_iff] at hw
      obtain ⟨u, hu, hw'⟩ := hw
      subst hw'
      exact asMutBorrowB?_uses_promise _ hd u (Option.mem_def.mpr hu)
  | both g₀ g₁ =>
      simp only [Gen.asMutBorrowBlkF?, Option.mem_def,
        Option.map_eq_some_iff] at hw
      obtain ⟨u, hu, hw'⟩ := hw
      subst hw'
      exact asMutBorrowB?_uses_promise _ hd u (Option.mem_def.mpr hu)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => exact absurd hw (Option.not_mem_none w)

/-- ⚠ …and its current half, by the same five arms. -/
theorem asMutBorrowBlkF?_uses_current {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutBorrowBlkF?, w.2.2.2.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ with
      | mutBorrow β₀ σp σc =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact hd
      | lit _ => exact absurd hw (Option.not_mem_none w)
      | var _ => exact absurd hw (Option.not_mem_none w)
      | tuple _ => exact absurd hw (Option.not_mem_none w)
      | mutLoan _ _ => exact absurd hw (Option.not_mem_none w)
      | shrBorrow _ _ => exact absurd hw (Option.not_mem_none w)
      | shrLoan _ _ => exact absurd hw (Option.not_mem_none w)
      | box _ => exact absurd hw (Option.not_mem_none w)
      | adt _ _ _ => exact absurd hw (Option.not_mem_none w)
      | cons _ _ _ _ _ => exact absurd hw (Option.not_mem_none w)
      | bot _ => exact absurd hw (Option.not_mem_none w)
  | base h =>
      simp only [Gen.asMutBorrowBlkF?, Option.mem_def,
        Option.map_eq_some_iff] at hw
      obtain ⟨u, hu, hw'⟩ := hw
      subst hw'
      exact asMutBorrowB?_uses_current _ hd u (Option.mem_def.mpr hu)
  | both g₀ g₁ =>
      simp only [Gen.asMutBorrowBlkF?, Option.mem_def,
        Option.map_eq_some_iff] at hw
      obtain ⟨u, hu, hw'⟩ := hw
      subst hw'
      exact asMutBorrowB?_uses_current _ hd u (Option.mem_def.mpr hu)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ => exact absurd hw (Option.not_mem_none w)

/-- ⚠ **The chain lift of the promise half**, in the same nine lines as every
    other chain lift here. -/
theorem chain_asMutBorrowBlkF?_uses_promise {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutBorrowBlkF?, v.2.2.2.2.2.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkF?, Option.mem_def,
        Option.map_eq_some_iff] at hv
      obtain ⟨u, hu, hv'⟩ := hv
      subst hv'
      exact asMutBorrowBlkF?_uses_promise g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkF?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asMutBorrowBlkF?_uses_promise g hd.1 u (Option.mem_def.mpr hu),
            ?_⟩
          exact castLeft_allUses _ _
            (chain_asMutBorrowBlkF?_uses_promise c hd.2 t
              (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

/-- ⚠ …and of the current half. -/
theorem chain_asMutBorrowBlkF?_uses_current {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutBorrowBlkF?, v.2.2.2.2.2.2.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkF?, Option.mem_def,
        Option.map_eq_some_iff] at hv
      obtain ⟨u, hu, hv'⟩ := hv
      subst hv'
      exact asMutBorrowBlkF?_uses_current g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkF?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asMutBorrowBlkF?_uses_current g hd.1 u (Option.mem_def.mpr hu),
            ?_⟩
          exact castLeft_allUses _ _
            (chain_asMutBorrowBlkF?_uses_current c hd.2 t
              (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

/-! ### FF-view `AllUses` preservation (laneH1) — the negative-reachability re-audit.

`Gen.asMutBorrowBlkFF?`'s only new behaviour over `Gen.asMutBorrowBlkF?` is the `flip` arm,
whose children are `Gen.flip` of the inner block's children.  `flip` is **transparent** to
`Gen.Uses` (`Gen.Uses.of_flip`/`Gen.Uses.flip`), so the children preserve `Uses NDS` — hence
the two new `Reachable` descents preserve the `NoDeclSub` invariant, and every `AllUses`-routed
negative fact survives. -/
theorem asMutBorrowBlkFF?_uses_promise {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutBorrowBlkFF?, w.2.2.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | flip g₀ =>
      simp only [Gen.asMutBorrowBlkFF?] at hw
      cases hg : g₀.asMutBorrowBlkF? with
      | none => rw [hg] at hw; exact absurd hw (Option.not_mem_none w)
      | some w' =>
          rw [hg, Option.mem_def] at hw
          injection hw with hw'; subst hw'
          exact ⟨hd.1, asMutBorrowBlkF?_uses_promise g₀ hd.2 w' (Option.mem_def.mpr hg)⟩
  | base h => exact asMutBorrowBlkF?_uses_promise (Gen.base h) hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asMutBorrowBlkF?_uses_promise _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | both _ _ => exact asMutBorrowBlkF?_uses_promise _ hd w hw

theorem asMutBorrowBlkFF?_uses_current {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutBorrowBlkFF?, w.2.2.2.2.2.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | flip g₀ =>
      simp only [Gen.asMutBorrowBlkFF?] at hw
      cases hg : g₀.asMutBorrowBlkF? with
      | none => rw [hg] at hw; exact absurd hw (Option.not_mem_none w)
      | some w' =>
          rw [hg, Option.mem_def] at hw
          injection hw with hw'; subst hw'
          exact ⟨hd.1, asMutBorrowBlkF?_uses_current g₀ hd.2 w' (Option.mem_def.mpr hg)⟩
  | base h => exact asMutBorrowBlkF?_uses_current (Gen.base h) hd w hw
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact asMutBorrowBlkF?_uses_current _ hd w hw
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | both _ _ => exact asMutBorrowBlkF?_uses_current _ hd w hw

theorem chain_asMutBorrowBlkFF?_uses_promise {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutBorrowBlkFF?, v.2.2.2.2.2.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkFF?, Option.mem_def,
        Option.map_eq_some_iff] at hv
      obtain ⟨u, hu, hv'⟩ := hv
      subst hv'
      exact asMutBorrowBlkFF?_uses_promise g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkFF?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asMutBorrowBlkFF?_uses_promise g hd.1 u (Option.mem_def.mpr hu),
            ?_⟩
          exact castLeft_allUses _ _
            (chain_asMutBorrowBlkFF?_uses_promise c hd.2 t
              (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

theorem chain_asMutBorrowBlkFF?_uses_current {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutBorrowBlkFF?, v.2.2.2.2.2.2.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkFF?, Option.mem_def,
        Option.map_eq_some_iff] at hv
      obtain ⟨u, hu, hv'⟩ := hv
      subst hv'
      exact asMutBorrowBlkFF?_uses_current g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asMutBorrowBlkFF?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asMutBorrowBlkFF?_uses_current g hd.1 u (Option.mem_def.mpr hu),
            ?_⟩
          exact castLeft_allUses _ _
            (chain_asMutBorrowBlkFF?_uses_current c hd.2 t
              (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

theorem asMutLoanSameLast?_uses {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutLoanSameLast?, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h => obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw; subst hw'; exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutLoanSameLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ =>
      rw [show Gen.asMutLoanSameLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | both _ _ =>
      rw [show Gen.asMutLoanSameLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)

theorem asShrLoanRightLast?_uses {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asShrLoanRightLast?, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h => obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw; subst hw'; exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asShrLoanRightLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ =>
      rw [show Gen.asShrLoanRightLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | both _ _ =>
      rw [show Gen.asShrLoanRightLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)

theorem asMutLoanDeadLeftFirst?_uses {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutLoanDeadLeftFirst?, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h => obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw; subst hw'; exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutLoanDeadLeftFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ =>
      rw [show Gen.asMutLoanDeadLeftFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | both _ _ =>
      rw [show Gen.asMutLoanDeadLeftFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)

theorem asShrLoanDeadLeftFirst?_uses {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asShrLoanDeadLeftFirst?, w.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h => obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw; subst hw'; exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asShrLoanDeadLeftFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ =>
      rw [show Gen.asShrLoanDeadLeftFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | both _ _ =>
      rw [show Gen.asShrLoanDeadLeftFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)

/-- The element left-endpoint transport keeps the element's constructors. -/
theorem uses_castLeft {p : Variance} {x x' y : Value} (hx : x = x')
    {g : Gen D Δ Γ p x y} (hgu : g.Uses NDS) :
    (hx ▸ g : Gen D Δ Γ p x' y).Uses NDS := by
  subst hx; exact hgu

/-- **The trailing-block end-read arm preserves the invariant.**  The child chain
    it produces is `cons g_prem (single content)`, where `g_prem` is the
    introduction's premise (`asMutLoanSameLast?`) and `content` is the block's
    content (`asMutLoanBlk?`); both `_uses` lemmas apply directly.

    ⭐⭐ **All three variances** (repaired by `laneRepair` after the laneLoan §L1 landing).
    ⛔ The `contravariant` / `invariant` branches used to read
    `rw [show GenChain.endReadArm? g blk = none from rfl] at hv` — an **inline re-derivation**
    of a `= none` fact, citing no lemma.  §L1 gave those polarities real arms
    (`GenChain.endReadArmCon?` / `endReadArmInv?`), so the shortcut died and the obligation had
    to be discharged for real.

    ⭐ It discharges to the *same* two element lemmas as the covariant branch, because the
    con/inv arms build their child chain with `GenChain.endReadCert2G` from the *same* two
    witnesses — `Gen.asMutLoanSameLast?`'s premise and `Gen.asMutLoanBlk?`'s content.  The third
    scrutinee `Gen.mutLoanDeadBinderR?` contributes only a `LftDead` to the re-attachment
    closure `mk`, which is a `SubtypeVT` function and carries no `Gen` node — so it cannot
    affect `AllUses`.  ⭐ That is the structural reason the invariant survives §L1 rather than
    merely happening to. -/
theorem endReadArm?_uses {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (hg : g.Uses NDS) (hb : blk.Uses NDS) :
    ∀ v ∈ GenChain.endReadArm? g blk, v.2.2.2.2.1.AllUses NDS := by
  intro v hv
  cases p with
  | covariant =>
      simp only [GenChain.endReadArm?] at hv
      split at hv
      case _ wg wb hwg hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.endReadCert2, GenChain.AllUses]
          exact ⟨asMutLoanSameLast?_uses g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft _ (asMutLoanBlk?_uses blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)
  | contravariant =>
      simp only [GenChain.endReadArm?, GenChain.endReadArmCon?] at hv
      split at hv
      case _ wg wd wb hwg hwd hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.endReadCert2G, GenChain.AllUses]
          exact ⟨asMutLoanSameLast?_uses g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft _ (asMutLoanBlk?_uses blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)
  | invariant =>
      simp only [GenChain.endReadArm?, GenChain.endReadArmInv?] at hv
      split at hv
      case _ wg wd wb hwg hwd hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.endReadCert2G, GenChain.AllUses]
          exact ⟨asMutLoanSameLast?_uses g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft _ (asMutLoanBlk?_uses blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)

theorem chain_asMutLoanSame?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutLoanSame?, v.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutLoanSame?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutLoanSameLast?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g (.single blk), hd, v, hv => by
      simp only [GenChain.asMutLoanSame?] at hv
      split at hv
      case _ =>
          exact endReadArm?_uses g blk hd.1 hd.2 v hv
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨hd.1,
            chain_asMutLoanSame?_uses (.single blk) hd.2 u (Option.mem_def.mpr hu)⟩
  | _, _, .cons g (.cons g' t), hd, v, hv => by
      simp only [GenChain.asMutLoanSame?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨hd.1,
            chain_asMutLoanSame?_uses (.cons g' t) hd.2 u (Option.mem_def.mpr hu)⟩

/-- **The shared trailing-block end-read arm preserves the invariant.**  Mirror of
    `endReadArm?_uses` over `Gen.asShrLoanRightLast?` and `Gen.asShrLoanBlk?`.

    ⭐⭐ **All three variances** (repaired by `laneRepair` after the laneLoan §L1 landing);
    see the mutable twin's docstring for why the con/inv arms discharge to the same two
    element lemmas as the covariant one.

    ⚠ **Docstring corrected by `laneRepair`.**  This note used to open with
    *"`GenChain.shrEndReadArm?` is currently **NOT wired into** `GenChain.asShrLoanRight?`
    (`lanefg3` folded it in and then reverted the wiring)… so `chain_asShrLoanRight?_uses`
    below does **not** need this lemma today"*.  ⛔ **That is stale.**
    `GenChain.asShrLoanRight?`'s `cons`/`none`/`single` alternative in `Step/Loans.lean` now
    reads `GenChain.shrEndReadArm? g blk`, so the wiring **did** land and
    `chain_asShrLoanRight?_uses` **does** depend on this lemma — confirmed independently by the
    `unreachableTactic` linter firing on the second alternative of that clause's `first`
    combinator.  The "pre-paid repair" the note promised has therefore already been spent. -/
theorem shrEndReadArm?_uses {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (blk : Gen D Δ Γ p m b)
    (hg : g.Uses NDS) (hb : blk.Uses NDS) :
    ∀ v ∈ GenChain.shrEndReadArm? g blk, v.2.2.2.2.1.AllUses NDS := by
  intro v hv
  cases p with
  | covariant =>
      simp only [GenChain.shrEndReadArm?] at hv
      split at hv
      case _ wg wb hwg hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.shrEndReadCert2, GenChain.AllUses]
          exact ⟨asShrLoanRightLast?_uses g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft _ (asShrLoanBlk?_uses blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)
  | contravariant =>
      simp only [GenChain.shrEndReadArm?, GenChain.shrEndReadArmCon?] at hv
      split at hv
      case _ wg wd wb hwg hwd hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.endReadCert2G, GenChain.AllUses]
          exact ⟨asShrLoanRightLast?_uses g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft _ (asShrLoanBlk?_uses blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)
  | invariant =>
      simp only [GenChain.shrEndReadArm?, GenChain.shrEndReadArmInv?] at hv
      split at hv
      case _ wg wd wb hwg hwd hwb =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          simp only [GenChain.endReadCert2G, GenChain.AllUses]
          exact ⟨asShrLoanRightLast?_uses g hg wg (Option.mem_def.mpr hwg),
            uses_castLeft _ (asShrLoanBlk?_uses blk hb wb (Option.mem_def.mpr hwb))⟩
      case _ =>
          rw [Option.mem_def] at hv
          exact absurd hv (by simp)

theorem chain_asShrLoanRight?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asShrLoanRight?, v.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asShrLoanRight?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asShrLoanRightLast?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g (.single blk), hd, v, hv => by
      simp only [GenChain.asShrLoanRight?] at hv
      split at hv
      case _ =>
          -- ⭐ Collapsed by `laneRepair`: the wiring the note below described as toggling is
          -- now frozen by the laneLoan §L1 landing, and `GenChain.asShrLoanRight?` reads
          -- `GenChain.shrEndReadArm? g blk` here.  The `first | … | exact absurd hv (by simp)`
          -- hedge that stood here was reported unreachable by the `unreachableTactic` linter.
          exact shrEndReadArm?_uses g blk hd.1 hd.2 v hv
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨hd.1,
            chain_asShrLoanRight?_uses (.single blk) hd.2 u (Option.mem_def.mpr hu)⟩
  | _, _, .cons g (.cons g' t), hd, v, hv => by
      simp only [GenChain.asShrLoanRight?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨hd.1,
            chain_asShrLoanRight?_uses (.cons g' t) hd.2 u (Option.mem_def.mpr hu)⟩

theorem chain_asMutLoanDeadLeft?_uses {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (hd : c.AllUses NDS) :
    ∀ v ∈ c.asMutLoanDeadLeft?, v.2.2.2.2.1.AllUses NDS := by
  intro v hv
  cases c with
  | single g =>
      simp only [GenChain.asMutLoanDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutLoanDeadLeftFirst?_uses g hd u (Option.mem_def.mpr hu)
  | cons g rest =>
      simp only [GenChain.asMutLoanDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨asMutLoanDeadLeftFirst?_uses g hd.1 u (Option.mem_def.mpr hu),
            hd.2⟩

theorem chain_asShrLoanDeadLeft?_uses {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (hd : c.AllUses NDS) :
    ∀ v ∈ c.asShrLoanDeadLeft?, v.2.2.2.2.1.AllUses NDS := by
  intro v hv
  cases c with
  | single g =>
      simp only [GenChain.asShrLoanDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asShrLoanDeadLeftFirst?_uses g hd u (Option.mem_def.mpr hu)
  | cons g rest =>
      simp only [GenChain.asShrLoanDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨asShrLoanDeadLeftFirst?_uses g hd.1 u (Option.mem_def.mpr hu),
            hd.2⟩

/-- **The mutable loan-run dead-left descent preserves the invariant.** -/
theorem chain_asMutLoanRunDeadLeft?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutLoanRunDeadLeft?, v.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutLoanRunDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutLoanDeadLeftFirst?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g t, hd, v, hv => by
      simp only [GenChain.asMutLoanRunDeadLeft?] at hv
      split at hv
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨asMutLoanDeadLeftFirst?_uses g hd.1 u (Option.mem_def.mpr hu),
            hd.2⟩
      case _ =>
          split at hv
          case _ u t' hu ht =>
              rw [Option.mem_def] at hv
              injection hv with hv'
              subst hv'
              refine ⟨asMutLoanB?_uses g hd.1 u (Option.mem_def.mpr hu), ?_⟩
              exact castLeft_allUses _ _
                (chain_asMutLoanRunDeadLeft?_uses t hd.2 t'
                  (Option.mem_def.mpr ht))
          case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

/-- **The shared loan-run dead-left descent preserves the invariant.** -/
theorem chain_asShrLoanRunDeadLeft?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asShrLoanRunDeadLeft?, v.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asShrLoanRunDeadLeft?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asShrLoanDeadLeftFirst?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g t, hd, v, hv => by
      simp only [GenChain.asShrLoanRunDeadLeft?] at hv
      split at hv
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨asShrLoanDeadLeftFirst?_uses g hd.1 u (Option.mem_def.mpr hu),
            hd.2⟩
      case _ =>
          split at hv
          case _ u t' hu ht =>
              rw [Option.mem_def] at hv
              injection hv with hv'
              subst hv'
              refine ⟨asShrLoanB?_uses g hd.1 u (Option.mem_def.mpr hu), ?_⟩
              exact castLeft_allUses _ _
                (chain_asShrLoanRunDeadLeft?_uses t hd.2 t'
                  (Option.mem_def.mpr ht))
          case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

/-- Context weakening keeps an element's constructors. -/
theorem mono_uses {Γ' : LftCtx} {p : Variance} {a b : Value}
    (hΓ : Ctx.Le Γ Γ') : (g : Gen D Δ Γ p a b) → {S : GenKinds} →
    g.Uses S → (g.mono hΓ).Uses S
  | .base _, _, _ => trivial
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _, _, h => h
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, _, h => h
  | .flip g₀, _, h => ⟨h.1, mono_uses hΓ g₀ h.2⟩
  | .both g₀ g₁, _, h => ⟨h.1, mono_uses hΓ g₀ h.2.1, mono_uses hΓ g₁ h.2.2⟩

/-- …and a chain's. -/
theorem chain_mono_allUses {Γ' : LftCtx} {p : Variance} : {a b : Value} →
    (hΓ : Ctx.Le Γ Γ') → (c : GenChain D Δ Γ p a b) → {S : GenKinds} →
    c.AllUses S → (c.mono hΓ).AllUses S
  | _, _, hΓ, .single g, _, h => mono_uses hΓ g h
  | _, _, hΓ, .cons g t, _, h =>
      ⟨mono_uses hΓ g h.1, chain_mono_allUses hΓ t h.2⟩

/-- Reversal only adds `Gen.flip` wrappers, which `NDS` permits. -/
theorem reverseAux_allUses {p : Variance} {d : Value} : {m b : Value} →
    (t : GenChain D Δ Γ p m b) → (acc : GenChain D Δ Γ p.reverse m d) →
    t.AllUses NDS → acc.AllUses NDS →
    (GenChain.reverseAux t acc).AllUses NDS
  | _, _, .single _, _, ht, ha => ⟨⟨trivial, ht⟩, ha⟩
  | _, _, .cons g t, acc, ht, ha =>
      reverseAux_allUses t (.cons g.flip acc) ht.2 ⟨⟨trivial, ht.1⟩, ha⟩

/-- …and the top-level reversal, which §114.4 needs for the splice's promise
    half. -/
theorem reverse_allUses {p : Variance} :
    ∀ {a b : Value} (c : GenChain D Δ Γ p a b),
      c.AllUses NDS → c.reverse.AllUses NDS
  | _, _, .single _, h => ⟨trivial, h⟩
  | _, _, .cons g t, h => reverseAux_allUses t (.single g.flip) h.2 ⟨trivial, h.1⟩

theorem asMutLoanRightLast?_uses {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutLoanRightLast?, w.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h => obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw; subst hw'; exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutLoanRightLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ =>
      rw [show Gen.asMutLoanRightLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | both _ _ =>
      rw [show Gen.asMutLoanRightLast? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)

theorem asMutLoanRightFirst?_uses {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hd : g.Uses NDS) :
    ∀ w ∈ g.asMutLoanRightFirst?, w.2.2.2.2.2.1.Uses NDS := by
  intro w hw
  cases g with
  | base h => obtain ⟨v, _, hw'⟩ := Option.mem_map.mp hw; subst hw'; exact trivial
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.asMutLoanRightFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hd id
  | flip _ =>
      rw [show Gen.asMutLoanRightFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)
  | both _ _ =>
      rw [show Gen.asMutLoanRightFirst? _ = none from rfl] at hw
      exact absurd hw (Option.not_mem_none w)

/-- **The front reading of the gated introduction preserves the invariant** —
    the tail is reversed, which only adds `Gen.flip`s. -/
theorem chain_asMutLoanRightFirst?_uses {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (hd : c.AllUses NDS) :
    ∀ v ∈ c.asMutLoanRightFirst?, v.2.2.2.2.1.AllUses NDS := by
  intro v hv
  cases c with
  | single g =>
      simp only [GenChain.asMutLoanRightFirst?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutLoanRightFirst?_uses g hd u (Option.mem_def.mpr hu)
  | cons g t =>
      simp only [GenChain.asMutLoanRightFirst?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact reverseAux_allUses _ _ (chain_mono_allUses _ t hd.2)
            (asMutLoanRightFirst?_uses g hd.1 u (Option.mem_def.mpr hu))

/-- **The SCANNING front reading preserves the invariant** — the D22-contra
    landing (§434 Option A) repoints `Reachable.mutLoanRightFront` at the
    scanning view `GenChain.asMutLoanRightFirstScan?`, whose `cons` `none` branch
    descends into the tail.  The `snoc`-shaped scanning child keeps `AllUses NDS`
    by `allUses_append` over the reversed-tail child and the flipped, monotoned,
    cast head content — the same ingredients the head-only version uses, plus
    `asMutLoanB?_uses` for the deep gate.  (Proof transplanted from the
    axiom-clean `Scratch/ContraScan.chain_asMutLoanRightFirstScan?_uses`, which
    cannot be imported here as it lives downstream.) -/
theorem chain_asMutLoanRightFirstScan?_uses {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ GenChain.asMutLoanRightFirstScan? c, v.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutLoanRightFirstScan?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutLoanRightFirst?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g t, hd, v, hv => by
      simp only [GenChain.asMutLoanRightFirstScan?] at hv
      split at hv
      case _ =>
          split at hv
          case _ wg wt hwg hwt =>
              split at hv
              case _ => exact absurd hv (Option.not_mem_none v)
              case _ hs =>
                  rw [Option.mem_def] at hv
                  injection hv with hv'
                  subst hv'
                  simp only [GenChain.snoc]
                  refine allUses_append _ _ ?_ ?_
                  · exact chain_mono_allUses _ _
                      (chain_asMutLoanRightFirstScan?_uses t hd.2 wt
                        (Option.mem_def.mpr hwt))
                  · exact castEnds_uses _ _ _
                      (mono_uses _ _ ⟨trivial,
                        asMutLoanB?_uses g hd.1 wg (Option.mem_def.mpr hwg)⟩)
          case _ => exact absurd hv (Option.not_mem_none v)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact reverseAux_allUses _ _ (chain_mono_allUses _ t hd.2)
            (asMutLoanRightFirst?_uses g hd.1 u (Option.mem_def.mpr hu))
theorem chain_asMutLoanRight?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asMutLoanRight?, v.2.2.2.2.1.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asMutLoanRight?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asMutLoanRightLast?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g t, hd, v, hv => by
      simp only [GenChain.asMutLoanRight?] at hv
      split at hv
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact ⟨mono_uses _ g hd.1,
            chain_asMutLoanRight?_uses t hd.2 u (Option.mem_def.mpr hu)⟩
      case _ hn =>
          split at hv
          case _ wg wt hg ht =>
              split at hv
              case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
              case _ hs hhs =>
                  rw [Option.mem_def] at hv
                  injection hv with hv'
                  subst hv'
                  refine ⟨mono_uses _ _
                    (asMutLoanRightLast?_uses g hd.1 wg (Option.mem_def.mpr hg)),
                    ?_⟩
                  exact castLeft_allUses _ _ (chain_mono_allUses _ _
                    (chain_asMutLoan?_uses t hd.2 wt (Option.mem_def.mpr ht)))
          case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

theorem gen_castLeft_uses {p : Variance} {x x' y : Value} (hx : x = x')
    (g : Gen D Δ Γ p x y) {S : GenKinds} (h : g.Uses S) :
    (Gen.castLeft hx g).1.Uses S := by
  subst hx; exact h

theorem cancelMut?_uses {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hg : g.Uses NDS) (hh : h.Uses NDS) :
    ∀ r ∈ g.cancelMut? h, r.left.Uses NDS ∧ r.right.Uses NDS := by
  intro r hr
  simp only [Gen.cancelMut?] at hr
  split at hr
  case _ wg wh hwg hwh =>
      rw [Option.mem_def] at hr
      injection hr with hr'
      subst hr'
      exact ⟨asMutLoanSameLast?_uses g hg wg (Option.mem_def.mpr hwg),
        gen_castLeft_uses _ _
          (asMutLoanDeadLeftFirst?_uses h hh wh (Option.mem_def.mpr hwh))⟩
  case _ => rw [Option.mem_def] at hr; exact absurd hr (by simp)

theorem cancelShr?_uses {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hg : g.Uses NDS) (hh : h.Uses NDS) :
    ∀ r ∈ g.cancelShr? h, r.left.Uses NDS ∧ r.right.Uses NDS := by
  intro r hr
  simp only [Gen.cancelShr?] at hr
  split at hr
  case _ wg wh hwg hwh =>
      rw [Option.mem_def] at hr
      injection hr with hr'
      subst hr'
      exact ⟨asShrLoanRightLast?_uses g hg wg (Option.mem_def.mpr hwg),
        gen_castLeft_uses _ _
          (asShrLoanDeadLeftFirst?_uses h hh wh (Option.mem_def.mpr hwh))⟩
  case _ => rw [Option.mem_def] at hr; exact absurd hr (by simp)

theorem cancel?_uses {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hg : g.Uses NDS) (hh : h.Uses NDS) :
    ∀ r ∈ g.cancel? h, r.left.Uses NDS ∧ r.right.Uses NDS := by
  intro r hr
  simp only [Gen.cancel?] at hr
  split at hr
  case _ u hu =>
      rw [Option.mem_def] at hr
      injection hr with hr'
      subst hr'
      exact cancelMut?_uses g h hg hh u (Option.mem_def.mpr hu)
  case _ hn => exact cancelShr?_uses g h hg hh r hr

theorem pairRewriteStep?_uses {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) {S : GenKinds} :
    ∀ r ∈ g.pairRewriteStep? h, r.left.Uses S ∧ r.right.Uses S := by
  intro r hr
  cases g with
  | base hg =>
      cases h with
      | base hh =>
          obtain ⟨v, _, hr'⟩ := Option.mem_map.mp hr
          subst hr'
          exact ⟨trivial, trivial⟩
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          rw [show Gen.pairRewriteStep? _ _ = none from rfl] at hr
          exact absurd hr (Option.not_mem_none r)
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          rw [show Gen.pairRewriteStep? _ _ = none from rfl] at hr
          exact absurd hr (Option.not_mem_none r)
      | flip _ =>
          rw [show Gen.pairRewriteStep? _ _ = none from rfl] at hr
          exact absurd hr (Option.not_mem_none r)
      | both _ _ =>
          rw [show Gen.pairRewriteStep? _ _ = none from rfl] at hr
          exact absurd hr (Option.not_mem_none r)
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.pairRewriteStep? _ _ = none from rfl] at hr
      exact absurd hr (Option.not_mem_none r)
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rw [show Gen.pairRewriteStep? _ _ = none from rfl] at hr
      exact absurd hr (Option.not_mem_none r)
  | flip _ =>
      rw [show Gen.pairRewriteStep? _ _ = none from rfl] at hr
      exact absurd hr (Option.not_mem_none r)
  | both _ _ =>
      rw [show Gen.pairRewriteStep? _ _ = none from rfl] at hr
      exact absurd hr (Option.not_mem_none r)

theorem pairStep?_uses {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) (hg : g.Uses NDS) (hh : h.Uses NDS) :
    ∀ r ∈ g.pairStep? h, r.left.Uses NDS ∧ r.right.Uses NDS := by
  intro r hr
  simp only [Gen.pairStep?] at hr
  split at hr
  case _ u hu =>
      rw [Option.mem_def] at hr
      injection hr with hr'
      subst hr'
      exact cancel?_uses g h hg hh u (Option.mem_def.mpr hu)
  case _ hn => exact pairRewriteStep?_uses g h r hr

theorem pairContract?_uses {p : Variance} {a m b : Value} (g : Gen D Δ Γ p a m)
    (h : Gen D Δ Γ p m b) {S : GenKinds} :
    ∀ r ∈ g.pairContract? h, r.elem.Uses S := by
  intro r hr
  simp only [Gen.pairContract?] at hr
  split at hr
  case _ hw =>
      cases g with
      | base hg =>
          cases h with
          | base hh =>
              obtain ⟨v, _, hr'⟩ := Option.mem_map.mp hr
              subst hr'
              exact trivial
          | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hr (by simp)
          | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hr (by simp)
          | flip _ => exact absurd hr (by simp)
          | both _ _ => exact absurd hr (by simp)
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hr (by simp)
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hr (by simp)
      | flip _ => exact absurd hr (by simp)
      | both _ _ => exact absurd hr (by simp)
  case _ => exact absurd hr (by simp)

/-- **The local-rewrite chain descent preserves the invariant.** -/
theorem chain_asLoanCancel?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asLoanCancel?, v.1.AllUses NDS
  | _, _, .single _, _, v, hv => by
      rw [show GenChain.asLoanCancel? _ = none from rfl] at hv
      exact absurd hv (Option.not_mem_none v)
  | _, _, .cons g (.single h), hd, v, hv => by
      simp only [GenChain.asLoanCancel?] at hv
      split at hv
      case _ hn =>
          split at hv
          case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
          case _ u hu =>
              rw [Option.mem_def] at hv
              injection hv with hv'
              subst hv'
              exact pairContract?_uses g h u (Option.mem_def.mpr hu)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          have hr := pairStep?_uses g h hd.1 hd.2 u (Option.mem_def.mpr hu)
          exact ⟨hr.1, hr.2⟩
  | _, _, .cons g (.cons h t), hd, v, hv => by
      simp only [GenChain.asLoanCancel?] at hv
      split at hv
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          have hr := pairStep?_uses g h hd.1 hd.2.1 u (Option.mem_def.mpr hu)
          exact ⟨hr.1, hr.2, hd.2.2⟩
      case _ hn =>
          split at hv
          case _ u hu =>
              rw [Option.mem_def] at hv
              injection hv with hv'
              subst hv'
              exact ⟨pairContract?_uses g h u (Option.mem_def.mpr hu), hd.2.2⟩
          case _ hn2 =>
              split at hv
              case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
              case _ u hu =>
                  rw [Option.mem_def] at hv
                  injection hv with hv'
                  subst hv'
                  exact ⟨hd.1, chain_asLoanCancel?_uses (.cons h t) hd.2 u
                    (Option.mem_def.mpr hu)⟩

/-- **The block-reading contraction preserves the invariant, for every `S`.**

    `Gen.pairContractBlk?` tries the shipped `Gen.pairContract?` first, so the
    first branch is the shipped lemma verbatim.  The genuinely new branch is
    `Gen.contractShrBlk?`, whose result is bundled with
    `∀ S : GenKinds, r.elem.Uses S` — because the contracted element it builds
    is a **`Gen.base`**, which uses no generalised constructor at all.  So the
    new arm cannot introduce a `declSub` (or anything else) that the parent did
    not already have. -/
theorem pairContractBlk?_uses {p : Variance} {a m b : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) {S : GenKinds} :
    ∀ r ∈ g.pairContractBlk? h, r.elem.Uses S := by
  intro r hr
  simp only [Gen.pairContractBlk?] at hr
  split at hr
  case _ u hu =>
      rw [Option.mem_def] at hr
      injection hr with hr'
      subst hr'
      exact pairContract?_uses g h u (Option.mem_def.mpr hu)
  case _ hn =>
      split at hr
      case _ hw =>
          obtain ⟨v, _, hr'⟩ := Option.mem_map.mp hr
          subst hr'
          exact v.2 S
      case _ => exact absurd hr (by simp)

/-- **The block-reading chain descent preserves the invariant.**  Verbatim the
    proof of `chain_asLoanCancel?_uses` with `pairContractBlk?_uses` in place of
    `pairContract?_uses`. -/
theorem chain_asLoanCancelBlk?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asLoanCancelBlk?, v.1.AllUses NDS
  | _, _, .single _, _, v, hv => by
      rw [show GenChain.asLoanCancelBlk? _ = none from rfl] at hv
      exact absurd hv (Option.not_mem_none v)
  | _, _, .cons g (.single h), hd, v, hv => by
      simp only [GenChain.asLoanCancelBlk?] at hv
      split at hv
      case _ hn =>
          split at hv
          case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
          case _ u hu =>
              rw [Option.mem_def] at hv
              injection hv with hv'
              subst hv'
              exact pairContractBlk?_uses g h u (Option.mem_def.mpr hu)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          have hr := pairStep?_uses g h hd.1 hd.2 u (Option.mem_def.mpr hu)
          exact ⟨hr.1, hr.2⟩
  | _, _, .cons g (.cons h t), hd, v, hv => by
      simp only [GenChain.asLoanCancelBlk?] at hv
      split at hv
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          have hr := pairStep?_uses g h hd.1 hd.2.1 u (Option.mem_def.mpr hu)
          exact ⟨hr.1, hr.2, hd.2.2⟩
      case _ hn =>
          split at hv
          case _ u hu =>
              rw [Option.mem_def] at hv
              injection hv with hv'
              subst hv'
              exact ⟨pairContractBlk?_uses g h u (Option.mem_def.mpr hu), hd.2.2⟩
          case _ hn2 =>
              split at hv
              case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
              case _ u hu =>
                  rw [Option.mem_def] at hv
                  injection hv with hv'
                  subst hv'
                  exact ⟨hd.1, chain_asLoanCancelBlk?_uses (.cons h t) hd.2 u
                    (Option.mem_def.mpr hu)⟩

theorem castParts_uses {p : Variance} {x x' y y' : Value} (hx : x = x')
    (hy : y = y') (g : Gen D Δ Γ p x y) {S : GenKinds} (h : g.Uses S) :
    (Gen.castParts hx hy g).1.Uses S := by
  subst hx; subst hy; exact h

theorem chain_castEnds_allUses {p : Variance} {x x' y y' : Value} (hx : x = x')
    (hy : y = y') (c : GenChain D Δ Γ p x y) {S : GenKinds} (h : c.AllUses S) :
    (GenChain.castEnds hx hy c).1.AllUses S := by
  subst hx; subst hy; exact h

/-- **The ADT header of an element preserves the invariant.**  The `declSub` arm
    is the one that would produce a `declSub`, and it is killed by the
    hypothesis. -/
theorem asAdtHeader?_uses {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) → g.Uses NDS →
    ∀ w ∈ g.asAdtHeader?, w.hdr.Uses NDS
  | .base h, _, w, hw => by
      simp only [Gen.asAdtHeader?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact trivial
  | .subst _ _ _ _ _ _ _ _ _ _ _ _ _, _, w, hw => by
      simp only [Gen.asAdtHeader?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact castParts_uses _ _ _ trivial
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, hd, w, hw => absurd hd id
  | .flip g₀, hd, w, hw => by
      simp only [Gen.asAdtHeader?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact ⟨trivial, asAdtHeader?_uses g₀ hd.2 u (Option.mem_def.mpr hu)⟩
  | .both g₀ g₁, hd, w, hw => by
      simp only [Gen.asAdtHeader?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine ⟨trivial, ?_, ?_⟩
          · exact asAdtHeader?_uses g₀ hd.2.1 u (Option.mem_def.mpr hu)
          · exact castParts_uses _ _ _
              (asAdtHeader?_uses g₁ hd.2.2 v (Option.mem_def.mpr hv))
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)

/-- **The ADT header chain descent preserves the invariant.** -/
theorem chain_asAdtHeader?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ v ∈ c.asAdtHeader?, v.hdr.AllUses NDS
  | _, _, .single g, hd, v, hv => by
      simp only [GenChain.asAdtHeader?] at hv
      split at hv
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          exact asAdtHeader?_uses g hd u (Option.mem_def.mpr hu)
  | _, _, .cons g c, hd, v, hv => by
      simp only [GenChain.asAdtHeader?] at hv
      split at hv
      case _ u t hu ht =>
          rw [Option.mem_def] at hv
          injection hv with hv'
          subst hv'
          refine ⟨asAdtHeader?_uses g hd.1 u (Option.mem_def.mpr hu), ?_⟩
          exact chain_castEnds_allUses _ _ _
            (chain_asAdtHeader?_uses c hd.2 t (Option.mem_def.mpr ht))
      case _ => rw [Option.mem_def] at hv; exact absurd hv (by simp)

theorem castVariance_uses {v v' : Variance} {a b : Value} (h : v = v')
    (g : Gen D Δ Γ v a b) {S : GenKinds} (hg : g.Uses S) :
    (Gen.castVariance h g).1.Uses S := by
  subst h; exact hg

theorem castRoots_uses {p : Variance} {x x' y y' : Value} (hx : x = x')
    (hy : y = y') (g : Gen D Δ Γ p x y) {S : GenKinds} (hg : g.Uses S) :
    (Gen.castRoots hx hy g).1.Uses S := by
  subst hx; subst hy; exact hg

/-- `Gen.toInvariant` builds a `both` (of the two, or of their flips), or hands
    back its first argument. -/
theorem toInvariant_uses {v : Variance} {x y : Value} {s₁ t₁ s₂ t₂ : Nat}
    (g : Gen D Δ Γ v x y) (g' : Gen D Δ Γ v y x)
    (h₁ : Descends (0, g.declSize, g.mass) (0, s₁, t₁))
    (h₂ : Descends (0, g'.declSize, g'.mass) (0, s₂, t₂))
    (hg : g.Uses NDS) (hg' : g'.Uses NDS) :
    (Gen.toInvariant g g' h₁ h₂).1.Uses NDS := by
  cases v with
  | covariant => exact ⟨trivial, hg, hg'⟩
  | contravariant => exact ⟨trivial, ⟨trivial, hg'⟩, ⟨trivial, hg⟩⟩
  | invariant => exact hg

/-- One type argument of a `subst` block is itself a `subst` block. -/
theorem substArg_uses {p : Variance} {T_d : TypeDecl} {U : String}
    {βs : List (Option Lifetime)} {σs : List Value}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv : WfVariance D false p T_d (.adt U βs σs))
    (hwf : (Value.adt U βs σs).WellFormed D T_d.boundTyVarCtx)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (j : Nat) (hj : j < (σs.map (Value.substDecl T_d αs τs)).length)
    (hj' : j < (σs.map (Value.substDecl T_d αs' τs')).length) :
    (Gen.substArg hv hwf hα hτsh hok ps j hj hj').1.Uses NDS := by
  simp only [Gen.substArg]
  exact castRoots_uses _ _ _ trivial

/-- The `base` arm's arguments are `base`s. -/
theorem baseAdtArgs_uses {p : Variance} {a b : Value} {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (h : SubtypeVT D Δ Γ p a b) (ha : a = .adt T αs τs)
    (hb : b = .adt T αs' τs') (hnr : h.isReflB = false)
    (j : Nat) (hj : j < τs.length) (hj' : j < τs'.length) :
    ((Gen.baseAdtArgs h ha hb hnr).args j hj hj').Uses NDS := by
  subst ha; subst hb; exact trivial

/-- The `flip` arm's arguments are `flip`s of the child's. -/
theorem adtArgsG_flip_uses {p : Variance} {T : String} {τs τs' : List Value}
    {rs : List (Root D Δ)} {ns : List DerivSkel} {s t : Nat}
    (w : AdtArgsG D Δ Γ p T τs τs' rs ns s t)
    (hw : ∀ j hj hj', (w.args j hj hj').Uses NDS)
    (j : Nat) (hj : j < τs'.length) (hj' : j < τs.length) :
    ((AdtArgsG.flip w).args j hj hj').Uses NDS :=
  castVariance_uses _ _ ⟨trivial, hw j hj' hj⟩

/-- Casting an argument family keeps the invariant. -/
theorem adtArgsG_cast_uses {p : Variance} {T T₂ : String}
    {τs τs₂ τs' τs'₂ : List Value} {rs : List (Root D Δ)}
    {ns : List DerivSkel} {s t : Nat} (hT : T = T₂) (h₁ : τs = τs₂)
    (h₂ : τs' = τs'₂) (w : AdtArgsG D Δ Γ p T τs τs' rs ns s t)
    (hw : ∀ j hj hj', (w.args j hj hj').Uses NDS)
    (j : Nat) (hj : j < τs₂.length) (hj' : j < τs'₂.length) :
    ((AdtArgsG.cast hT h₁ h₂ w).args j hj hj').Uses NDS := by
  subst hT; subst h₁; subst h₂; exact hw j hj hj'

/-- The `both` arm's arguments are `Gen.toInvariant`s. -/
theorem adtArgsG_both_uses {T : String} {τs τs' : List Value}
    {rs₁ rs₂ : List (Root D Δ)} {ns₁ ns₂ : List DerivSkel}
    {s₁ t₁ s₂ t₂ : Nat}
    (w : AdtArgsG D Δ Γ .covariant T τs τs' rs₁ ns₁ s₁ t₁)
    (v : AdtArgsG D Δ Γ .covariant T τs' τs rs₂ ns₂ s₂ t₂)
    (hw : ∀ j hj hj', (w.args j hj hj').Uses NDS)
    (hv : ∀ j hj hj', (v.args j hj hj').Uses NDS)
    (j : Nat) (hj : j < τs.length) (hj' : j < τs'.length) :
    ((AdtArgsG.both w v).args j hj hj').Uses NDS :=
  toInvariant_uses _ _ _ _ (hw j hj hj') (hv j hj' hj)

/-- ✅ **The element-level ADT type-argument descent preserves the invariant.**
    The `declSub` arm is the one that would produce a `declSub`, and it is killed
    by the hypothesis. -/
theorem asAdtArg?_uses {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) → g.Uses NDS →
    ∀ w ∈ g.asAdtArg?, ∀ j hj hj', (w.2.2.2.2.2.2.2.args j hj hj').Uses NDS
  | .base h, _, w, hw, j, hj, hj' => by
      simp only [Gen.asAdtArg?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact baseAdtArgs_uses h u.2.2.2.2.2.1.down u.2.2.2.2.2.2.1.down
            u.2.2.2.2.2.2.2.down j hj hj'
  | .subst T_d σ₀ αs αs' τs τs' hv hwf har hα hτsh hok ps, _, w, hw, j, hj, hj' => by
      cases σ₀ with
      | adt U βs σs =>
          simp only [Gen.asAdtArg?] at hw
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact substArg_uses hv hwf hα hτsh hok ps j hj hj'
      | _ =>
          simp only [Gen.asAdtArg?] at hw
          exact absurd hw (Option.not_mem_none w)
  | .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, hd, w, hw, j, hj, hj' => absurd hd id
  | .flip g₀, hd, w, hw, j, hj, hj' => by
      simp only [Gen.asAdtArg?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact adtArgsG_flip_uses _
            (fun j hj hj' => asAdtArg?_uses g₀ hd.2 u (Option.mem_def.mpr hu) j hj hj')
            j hj hj'
  | .both g₀ g₁, hd, w, hw, j, hj, hj' => by
      simp only [Gen.asAdtArg?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact adtArgsG_both_uses _ _
            (fun j hj hj' =>
              asAdtArg?_uses g₀ hd.2.1 u (Option.mem_def.mpr hu) j hj hj')
            (fun j hj hj' => adtArgsG_cast_uses _ _ _ _
              (fun j hj hj' =>
                asAdtArg?_uses g₁ hd.2.2 v (Option.mem_def.mpr hv) j hj hj')
              j hj hj')
            j hj hj'
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)

/-- Casting an argument *chain* family keeps the invariant. -/
theorem adtArgsChain_cast_allUses {p : Variance} {T T₂ : String}
    {αs αs₂ αs' : List (Option Lifetime)} {τs τs₂ τs' : List Value}
    {rs : List (Root D Δ)} {ns : List DerivSkel} {s t : Nat} (hT : T = T₂)
    (hα : αs = αs₂) (hτ : τs = τs₂)
    (w : AdtArgsChain D Δ Γ p T αs αs' τs τs' rs ns s t)
    (hw : ∀ j hj hj', (w.args j hj hj').AllUses NDS)
    (j : Nat) (hj : j < τs₂.length) (hj' : j < τs'.length) :
    ((AdtArgsChain.cast hT hα hτ w).args j hj hj').AllUses NDS := by
  subst hT; subst hα; subst hτ; exact hw j hj hj'

/-- ✅ **The ADT type-argument chain descent preserves the invariant.** -/
theorem chain_asAdtArg?_uses {p : Variance} : {a b : Value} →
    (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ w ∈ c.asAdtArg?, ∀ j hj hj', (w.2.2.2.2.2.2.2.args j hj hj').AllUses NDS
  | _, _, .single g, hd, w, hw, j, hj, hj' => by
      simp only [GenChain.asAdtArg?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact asAdtArg?_uses g hd u (Option.mem_def.mpr hu) j hj hj'
  | _, _, .cons g c, hd, w, hw, j, hj, hj' => by
      simp only [GenChain.asAdtArg?] at hw
      split at hw
      case _ u t hu ht =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine ⟨asAdtArg?_uses g hd.1 u (Option.mem_def.mpr hu) j hj _, ?_⟩
          exact adtArgsChain_cast_allUses _ _ _ _
            (fun j hj hj' =>
              chain_asAdtArg?_uses c hd.2 t (Option.mem_def.mpr ht) j hj hj')
            j _ hj'
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)

/-- One field of a `Subtype-Adt` block is a `subst` block. -/
theorem fieldBlock_block_uses {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {ctor : Nat}
    (hb : AdtBlockOk D Δ T αs αs' τs τs' ctor)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs'[i]'(by omega)))
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (k : Nat) (hk : k < ((D.lookup T).ctor ctor).fields.length) :
    (Gen.adtBlockField hb hlenα hα hlenτ hτ k hk).1.Uses NDS := by
  simp only [Gen.adtBlockField, Gen.fieldBlock]
  exact trivial

/-- …and at the reverse polarity it is that block under one `flip`. -/
theorem fieldBlockContra_uses {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {ctor : Nat}
    (hb : AdtBlockOk D Δ T αs αs' τs τs' ctor)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] (αs'[i]'(by omega)))
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (k : Nat) (hk : k < ((D.lookup T).ctor ctor).fields.length) :
    (Gen.adtBlockFieldContra hb hlenα hα hlenτ hτ k hk).1.Uses NDS := by
  simp only [Gen.adtBlockFieldContra]
  exact ⟨trivial, fieldBlock_block_uses hb hlenα hα hlenτ hτ k hk⟩

/-- **Block birth at a `Subtype-Adt` element** produces `subst` blocks. -/
theorem adtBlockFields?_uses {p : Variance} {a b : Value} (ctor : Nat) :
    (h : SubtypeVT D Δ Γ p a b) →
    ∀ u ∈ Gen.adtBlockFields? ctor h, ∀ k hk hk',
      ((u.1).fs k hk hk').Uses NDS
  | .covariant h₀, u, hu, k, hk, hk' => by
      cases h₀ with
      | adt hv hv' hlenα hα hlenτ hτ =>
          simp only [Gen.adtBlockFields?] at hu
          split at hu
          case _ hb =>
              rw [Option.mem_def] at hu
              injection hu with hu'
              subst hu'
              exact castParts_uses _ _ _ (fieldBlock_block_uses hb hlenα hα hlenτ hτ k _)
          case _ => exact absurd hu (by simp)
      | _ => exact absurd hu (by simp [Gen.adtBlockFields?])
  | .contravariant h₀, u, hu, k, hk, hk' => by
      cases h₀ with
      | adt hv hv' hlenα hα hlenτ hτ =>
          simp only [Gen.adtBlockFields?] at hu
          split at hu
          case _ hb =>
              rw [Option.mem_def] at hu
              injection hu with hu'
              subst hu'
              exact castParts_uses _ _ _
                (fieldBlockContra_uses hb hlenα hα hlenτ hτ k _)
          case _ => exact absurd hu (by simp)
      | _ => exact absurd hu (by simp [Gen.adtBlockFields?])
  | .invariant _ _, u, hu, k, hk, hk' =>
      absurd hu (by simp [Gen.adtBlockFields?])

/-- **The field view of a real element** produces `base`s, or blocks. -/
theorem baseAdtFields?_uses {p : Variance} {a b : Value} (ctor : Nat)
    (h : SubtypeVT D Δ Γ p a b) :
    ∀ w ∈ Gen.baseAdtFields? ctor h, ∀ k hk hk', (w.fs k hk hk').Uses NDS := by
  intro w hw k hk hk'
  simp only [Gen.baseAdtFields?] at hw
  split at hw
  case _ hq =>
      obtain ⟨u, hu, hw'⟩ := Option.mem_map.mp hw
      subst hw'
      exact adtBlockFields?_uses ctor h u hu k hk hk'
  case _ w₀ hq =>
      split at hw
      case _ hc =>
          subst hc
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact trivial
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)

/-- The `flip` arm's fields are `flip`s. -/
theorem fieldsG_flip_uses {p : Variance} {a b : Value} {ctor n : Nat}
    {rs : List (Root D Δ)} {ns : List DerivSkel}
    (w : AdtFieldsG D Δ Γ p a b ctor n rs ns)
    (hw : ∀ k hk hk', (w.fs k hk hk').Uses NDS)
    (k : Nat) (hk : k < w.right.length) (hk' : k < w.left.length) :
    ((AdtFieldsG.flip w).fs k hk hk').Uses NDS :=
  ⟨trivial, hw k hk' hk⟩

/-- The `both` arm's fields are `both`s. -/
theorem fieldsG_both_uses {a b : Value} {ctor n m : Nat}
    {rs rs' : List (Root D Δ)} {ns ns' : List DerivSkel}
    (w : AdtFieldsG D Δ Γ .covariant a b ctor n rs ns)
    (v : AdtFieldsG D Δ Γ .covariant b a ctor m rs' ns')
    (hw : ∀ k hk hk', (w.fs k hk hk').Uses NDS)
    (hv : ∀ k hk hk', (v.fs k hk hk').Uses NDS)
    (k : Nat) (hk : k < w.left.length) (hk' : k < w.right.length) :
    ((AdtFieldsG.both w v).fs k hk hk').Uses NDS :=
  ⟨trivial, hw k hk hk', castParts_uses _ _ _ (hv k _ _)⟩

/-- ✅ **The element-level ADT field descent preserves the invariant.** -/
theorem asAdtField?_uses {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (g : Gen D Δ Γ p a b) → g.Uses NDS →
    ∀ w ∈ g.asAdtField? hD ctor, ∀ k hk hk', (w.fs k hk hk').Uses NDS
  | _, _, .base h, _, w, hw, k, hk, hk' => by
      simp only [Gen.asAdtField?] at hw
      exact baseAdtFields?_uses ctor h w hw k hk hk'
  | _, _, .subst T_d σ₀ αs αs' τs τs' hv hwf har hα hτsh hok ps, _,
      w, hw, k, hk, hk' => by
      cases σ₀ with
      | cons U m βs σs υs =>
          simp only [Gen.asAdtField?] at hw
          split at hw
          case _ hc =>
              subst hc
              rw [Option.mem_def] at hw
              injection hw with hw'
              subst hw'
              simp only [Gen.consAdtFields, Gen.fieldCurrent]
              exact castParts_uses _ _ _ trivial
          case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      | adt U βs σs =>
          simp only [Gen.asAdtField?] at hw
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          simp only [Gen.adtAdtFields, Gen.fieldPromote]
          exact castParts_uses _ _ _ trivial
      | var _ => exact absurd hw (by simp [Gen.asAdtField?])
      | lit _ => exact absurd hw (by simp [Gen.asAdtField?])
      | bot _ => exact absurd hw (by simp [Gen.asAdtField?])
      | box _ => exact absurd hw (by simp [Gen.asAdtField?])
      | tuple _ => exact absurd hw (by simp [Gen.asAdtField?])
      | mutBorrow _ _ _ => exact absurd hw (by simp [Gen.asAdtField?])
      | shrBorrow _ _ => exact absurd hw (by simp [Gen.asAdtField?])
      | mutLoan _ _ => exact absurd hw (by simp [Gen.asAdtField?])
      | shrLoan _ _ => exact absurd hw (by simp [Gen.asAdtField?])
  | _, _, .declSub _ _ _ _ _ _ _ _ _ _ _ _ _, hd, w, hw, k, hk, hk' =>
      absurd hd id
  | _, _, .flip g₀, hd, w, hw, k, hk, hk' => by
      simp only [Gen.asAdtField?] at hw
      obtain ⟨u, hu, hw'⟩ := Option.mem_map.mp hw
      subst hw'
      exact fieldsG_flip_uses u
        (fun k hk hk' => asAdtField?_uses hD ctor g₀ hd.2 u hu k hk hk') k hk hk'
  | _, _, .both g₀ g₁, hd, w, hw, k, hk, hk' => by
      simp only [Gen.asAdtField?] at hw
      split at hw
      case _ u v hu hv =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact fieldsG_both_uses u v
            (fun k hk hk' =>
              asAdtField?_uses hD ctor g₀ hd.2.1 u (Option.mem_def.mpr hu) k hk hk')
            (fun k hk hk' =>
              asAdtField?_uses hD ctor g₁ hd.2.2 v (Option.mem_def.mpr hv) k hk hk')
            k hk hk'
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)

/-- ✅ **The ADT field chain descent preserves the invariant.** -/
theorem chain_asAdtField?_uses {p : Variance} (hD : D.WellFormed) (ctor : Nat) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllUses NDS →
    ∀ w ∈ c.asAdtField? hD ctor, ∀ k hk hk', (w.fs k hk hk').AllUses NDS
  | _, _, .single g, hd, w, hw, k, hk, hk' => by
      simp only [GenChain.asAdtField?] at hw
      split at hw
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)
      case _ u hu =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          exact asAdtField?_uses hD ctor g hd u (Option.mem_def.mpr hu) k hk hk'
  | _, _, .cons g c, hd, w, hw, k, hk, hk' => by
      simp only [GenChain.asAdtField?] at hw
      split at hw
      case _ u t hu ht =>
          rw [Option.mem_def] at hw
          injection hw with hw'
          subst hw'
          refine ⟨asAdtField?_uses hD ctor g hd.1 u (Option.mem_def.mpr hu) k hk _,
            ?_⟩
          exact chain_castEnds_allUses _ _ _
            (chain_asAdtField?_uses hD ctor c hd.2 t (Option.mem_def.mpr ht) k _ _)
      case _ => rw [Option.mem_def] at hw; exact absurd hw (by simp)

/-- ⚠ **EMPTY as of §73.**  Every `Reachable` descent is discharged, so this
    structure has **no fields** and is inhabited by `⟨⟩`.
    ⭐⭐ **That emptiness is LOAD-BEARING**: it is the only reason
    `reachable_allUses_noDeclSub_uncond` — and everything resting on it, including
    `Assembly.globalCoverageA`'s `NoDeclSub.NDS` argument — can be stated with **no
    hypothesis**.  ⛔ Adding a field here silently re-conditionalises those results.

    ⛔ RETIRED — *"All sixteen `Reachable` descents are discharged"* and *"⚠ The two
    splice constructors of §114/§115 are **not** covered by this statement — they
    were added after it, and are neither descents nor `entry`."*
    ⚠ **Both numbers and the exclusion are stale.**  `GenChain.Reachable` now has
    **22** constructors, and `reachable_allUses_noDeclSub` below discharges **all
    22 by name** — `mutBorrowSplice`, `mutBorrowSpliceEnd` and `covHalfMutLoanRight`
    included.  Nothing is outstanding.

    Its four members were: `mutBorrowPromise` / `mutBorrowCurrent` — closed by
    §73's body repair to `GenChain.asMutBorrow?` (§72.5's recorded remedy); and
    `adtArg` / `adtField` — closed once §73 nested the declared-type match in
    `Gen.asAdtArg?` and `Gen.asAdtField?`, which is what made their equation
    lemmas generate at all (§73.2, §73.9).

    It is kept, empty, so that `reachable_allUses_noDeclSub`'s **statement does
    not change** and the supersession is visible rather than silent. -/
structure RemainingDescents (D : DeclCtx) (Δ : TyVarCtx) : Prop where

/-- ✅ **Every reachable chain uses no `declSub` element.**
    ⚠ The `_H : RemainingDescents D Δ` argument is **vacuous** — that structure is
    empty (see immediately above), so this theorem is unconditional in substance and
    `reachable_allUses_noDeclSub_uncond` states it without the argument.
    ⛔ RETIRED — this docstring said *"modulo the four descents of
    `RemainingDescents`"*, which contradicted the line directly above it.  There are
    no remaining descents; the induction below covers all 22 `Reachable`
    constructors.

    ⚠ The `normalise` case is the point of §72: it is discharged by
    `w.2.2.2.2.2.2.2`, the constructor-set clause `Normalised` now carries.
    Before §72 that case was **unprovable** (§71.4), and no amount of view work
    would have changed that. -/
theorem reachable_allUses_noDeclSub (_H : RemainingDescents D Δ)
    {Γ : LftCtx} {p : Variance} {a b : Value} {c : GenChain D Δ Γ p a b}
    (hr : c.Reachable) : c.AllUses NDS := by
  induction hr with
  | entry h₀ h₁ => exact ⟨trivial, trivial⟩
  | normalise ch hr w ih => exact w.2.2.2.2.2.2.2 NDS ih
  | box ch hr hnr r hr' ih => exact chain_asBox?_uses ch hnr ih r hr'
  | mutLoan ch hr r hr' ih => exact chain_asMutLoan?_uses ch ih r hr'
  | adtField ch hr hD ctor w hw k hk hk' ih =>
      exact chain_asAdtField?_uses hD ctor ch ih w hw k hk hk'
  | tuple ch hr hnr v hv i hi hi' ih =>
      exact chain_asTuple?_uses ch hnr ih v hv i hi hi'
  | adtHeader ch hr hd hh ih => exact chain_asAdtHeader?_uses ch ih hd hh
  | adtArg ch hr ar ha j hj hj' ih => exact chain_asAdtArg?_uses ch ih ar ha j hj hj'
  | shrLoan ch hr v hv ih => exact chain_asShrLoan?_uses ch ih v hv
  | mutBorrowPromise ch hr v hv ih => exact chain_asMutBorrow?_uses_promise ch ih v hv
  | mutBorrowCurrent ch hr v hv ih => exact chain_asMutBorrow?_uses_current ch ih v hv
  | mutBorrowPromiseBlkF ch hr v hv ih =>
      exact chain_asMutBorrowBlkF?_uses_promise ch ih v hv
  | mutBorrowCurrentBlkF ch hr v hv ih =>
      exact chain_asMutBorrowBlkF?_uses_current ch ih v hv
  | mutBorrowPromiseBlkFF ch hr v hv ih =>
      exact chain_asMutBorrowBlkFF?_uses_promise ch ih v hv
  | mutBorrowCurrentBlkFF ch hr v hv ih =>
      exact chain_asMutBorrowBlkFF?_uses_current ch ih v hv
  | mutLoanSameInterior ch hr d ih =>
      have happ :
          (d.split.left.append d.split.right).AllUses NDS := by
        rw [d.split.whole]
        exact ih
      have hleft := allUses_left_of_append d.split.left d.split.right happ
      have hright := allUses_right_of_append d.split.left d.split.right happ
      exact allUses_append _ _
        (chain_asMutLoanSame?_uses d.split.left hleft d.leftPayload
          d.leftPayload_mem)
        (castLeft_allUses _ _
          (chain_asMutLoan?_uses d.split.right hright d.rightPayload
            d.rightPayload_mem))
  | shrLoanRightInterior ch hr d ih =>
      have happ :
          (d.split.left.append d.split.right).AllUses NDS := by
        rw [d.split.whole]
        exact ih
      have hleft := allUses_left_of_append d.split.left d.split.right happ
      have hright := allUses_right_of_append d.split.left d.split.right happ
      exact allUses_append _ _
        (chain_asShrLoanRight?_uses d.split.left hleft d.leftPayload
          d.leftPayload_mem)
        (castLeft_allUses _ _
          (chain_asShrLoan?_uses d.split.right hright d.rightPayload
            d.rightPayload_mem))
  | loanCancelInterior ch hr d ih =>
      cases d with
      | mutable d =>
          have happ :
              (d.split.left.append d.split.right).AllUses NDS := by
            rw [d.split.whole]
            exact ih
          have hleft := allUses_left_of_append d.split.left d.split.right happ
          have hright := allUses_right_of_append d.split.left d.split.right happ
          exact allUses_append _ _
            (chain_asMutLoanSame?_uses d.split.left hleft d.leftPayload
              d.leftPayload_mem)
            (castLeft_allUses _ _
              (chain_asMutLoanRunDeadLeft?_uses d.split.right hright
                d.rightPayload d.rightPayload_mem))
      | shared d =>
          have happ :
              (d.split.left.append d.split.right).AllUses NDS := by
            rw [d.split.whole]
            exact ih
          have hleft := allUses_left_of_append d.split.left d.split.right happ
          have hright := allUses_right_of_append d.split.left d.split.right happ
          exact allUses_append _ _
            (chain_asShrLoanRight?_uses d.split.left hleft d.leftPayload
              d.leftPayload_mem)
            (castLeft_allUses _ _
              (chain_asShrLoanRunDeadLeft?_uses d.split.right hright
                d.rightPayload d.rightPayload_mem))
      | mutRight d =>
          have happ :
              (d.split.left.append d.split.right).AllUses NDS := by
            rw [d.split.whole]
            exact ih
          have hleft := allUses_left_of_append d.split.left d.split.right happ
          have hright := allUses_right_of_append d.split.left d.split.right happ
          exact allUses_append _ _
            (chain_mono_allUses _ _
              (chain_asMutLoanRight?_uses d.split.left hleft d.leftPayload
                d.leftPayload_mem))
            (castLeft_allUses _ _
              (chain_asMutLoanRunDeadLeft?_uses d.split.right hright
                d.rightPayload d.rightPayload_mem))
  | mutLoanSame ch hr v hv ih => exact chain_asMutLoanSame?_uses ch ih v hv  | shrLoanRight ch hr v hv ih => exact chain_asShrLoanRight?_uses ch ih v hv
  | mutLoanDeadLeft ch hr v hv ih => exact chain_asMutLoanDeadLeft?_uses ch ih v hv
  | mutLoanRunDeadLeft ch hr v hv ih =>
      exact chain_asMutLoanRunDeadLeft?_uses ch ih v hv
  | shrLoanDeadLeft ch hr v hv ih => exact chain_asShrLoanDeadLeft?_uses ch ih v hv
  | mutLoanRight ch hr v hv ih => exact chain_asMutLoanRight?_uses ch ih v hv
  | mutLoanRightFront ch hr v hv ih =>
      exact chain_asMutLoanRightFirstScan?_uses ch ih v hv
  | loanCancel ch hr v hv ih => exact chain_asLoanCancel?_uses ch ih v hv
  | loanCancelBlk ch hr v hv ih => exact chain_asLoanCancelBlk?_uses ch ih v hv
  | mutBorrowSplice ch hr v hv hk h ih =>
      exact allUses_append _ _
        (chain_mono_allUses hk _ (chain_asMutBorrowBlkF?_uses_current ch ih v hv))
        ⟨trivial, chain_mono_allUses hk _
          (reverse_allUses _ (chain_asMutBorrowBlkF?_uses_promise ch ih v hv))⟩
  | mutBorrowSpliceEnd ch hr v hv h ih =>
      exact allUses_append _ _
        (chain_asMutBorrowBlkF?_uses_current ch ih v hv)
        ⟨trivial, reverse_allUses _
          (chain_asMutBorrowBlkF?_uses_promise ch ih v hv)⟩
  | covHalfMutLoanRight ch hr v hv ih =>
      -- Lane C (H4): the invariant covariant-half `mutLoanRight` descent.  The
      -- child is declSub-free because `covHalfS` preserves `AllUses NDS`
      -- (`NDS.flip = True`) and `asMutLoanRight?` preserves it.
      exact chain_asMutLoanRight?_uses _
        (InvSplit.GenChain.covHalfS_uses trivial ch ih) v hv
  | conHalfMutLoanDeadLeft ch hr v hv ih =>
      -- `.both` arm order 1: contravariant-half `mutLoanDeadLeft` descent.  `conHalfS`
      -- preserves `AllUses NDS`, then `asMutLoanDeadLeft?` preserves it to the child.
      exact chain_asMutLoanDeadLeft?_uses _
        (InvSplit.GenChain.conHalfS_uses trivial ch ih) v hv
  | covHalfMutLoanDeadLeft ch hr v hv ih =>
      -- `.both` arm order 2: covariant-half `mutLoanDeadLeft` descent.
      exact chain_asMutLoanDeadLeft?_uses _
        (InvSplit.GenChain.covHalfS_uses trivial ch ih) v hv
  | conHalfMutLoanRight ch hr v hv ih =>
      -- `.both` arm order 2: contravariant-half `mutLoanRight` descent.
      exact chain_asMutLoanRight?_uses _
        (InvSplit.GenChain.conHalfS_uses trivial ch ih) v hv
  | covHalfMutBorrowPromise ch hr v hv ih =>
      -- laneQuant: the invariant covariant-half `mutBorrow` promise descent, same
      -- justification as `covHalfMutLoanRight` — `covHalfS` preserves `AllUses NDS`,
      -- then `asMutBorrow?` preserves it to the promise child.
      exact chain_asMutBorrow?_uses_promise _
        (InvSplit.GenChain.covHalfS_uses trivial ch ih) v hv
  | covHalfMutBorrowCurrent ch hr v hv ih =>
      exact chain_asMutBorrow?_uses_current _
        (InvSplit.GenChain.covHalfS_uses trivial ch ih) v hv
  | conHalfMutBorrowPromise ch hr v hv ih =>
      exact chain_asMutBorrow?_uses_promise _
        (InvSplit.GenChain.conHalfS_uses trivial ch ih) v hv
  | conHalfMutBorrowCurrent ch hr v hv ih =>
      exact chain_asMutBorrow?_uses_current _
        (InvSplit.GenChain.conHalfS_uses trivial ch ih) v hv

/-- ✅✅ **§71.4's `declSub` vacuity, UNCONDITIONALLY** — every reachable chain
    uses no `declSub` element, with **no** hypothesis.

    §72.4 proved this modulo four descents; §73 closed all four.  The residue row
    "a `declSub` block over any loan/borrow" is therefore **vacuous** on reachable
    chains.

    ⚠ This does *not* close the `sorry`: it shows one of the blocking rows can
    never occur, which is not the same as showing the fallback unreachable. -/
theorem reachable_allUses_noDeclSub_uncond {Γ : LftCtx} {p : Variance}
    {a b : Value} {c : GenChain D Δ Γ p a b} (hr : c.Reachable) :
    c.AllUses NDS :=
  reachable_allUses_noDeclSub ⟨⟩ hr

end NoDeclSub
end BorrowCheck.BC
