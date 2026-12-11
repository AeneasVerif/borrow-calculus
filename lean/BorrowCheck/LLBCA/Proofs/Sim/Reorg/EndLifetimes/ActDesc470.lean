module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitChainL457
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActNorm

/-!
# DESC-TRACK at an activated node and the activated leaf's BC data (round m473A, R8b)

`reports/bc3-wA-m473.md`, round R8b of `reports/bc3-wI-m470.md`.

* **`Value.actDescTr_of_wf_m470I`** (investigator m470I, kernel-checked in
  `w4/.../Tests/M470IActDescScratch.lean`; moved here verbatim): the TRACKED descent
  (`BC.SubtypeTF.FieldDescTr_m457I`) of an activated node's content against its stored type
  (`Value.actStored`), along any `Value.SLPathFP` path of the content.
* `Value.actStored_lifetimes_m473A`, `Value.actStored_tyWf_m473A`: the stored type's lifetimes are
  lifetimes of the node's BC view; the stored type is well formed.
* `BC.SubtypeTF.ReachedMBTrR_m473A` / `BC.SubtypeTF.reachedMBTrR_m473A`: m460A's
  `reachedMBTr_m460A` with the RightForget outcome TRACKED too (its loan region is then a lifetime
  of the stored type: the activated WRAP-V asks `ρ ∈ τ_s.lifetimes`).
* **`Env.actNormDataL_m473A`**: the activated twin of `Env.chainNormDataL_m460A` — at a well-formed
  activated node `u` (index `Α`), `M` read along an `SLPathFP` path of its content, under the
  goodness facts of VIS-NO-HBV: the content with `M` NORMED re-checks against the stored type; or
  a prefix node judgement of the tracked descent; or such a judgement at `M` itself.

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- **DESC-TRACK at an activated node** (investigator m470I, `reports/bc3-wI-m470.md` cp. 3): for
    an activated node `u` (stored type `τ_s`, well formed at `Α`), its content `c` and any
    `Value.SLPathFP` path `R` of `c` (BC image `R'`) reading `n`, the TRACKED descent of the stored
    typing `c ≤ τ_s` to `n`. -/
theorem Value.actDescTr_of_wf_m470I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {u c n : Value} {τ_s : BC.Ty} {R : PathElems} {R' : BC.PathElems}
    (hD : D.WellFormed) (hwfu : u.WellFormed D Δ Γh Α ad) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hsR : c.SLPathFP R R') (hrn : Read c R n) :
    BC.SubtypeTF.FieldDescTr_m457I D Δ.toBC Γh Α c.toBC τ_s R' n.toBC := by
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hfwf : c.toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have hty : HasType D Δ Γh Α c τ_s := by
    cases u with
    | activatedResBorrow =>
        simp only [Value.actStored, Value.childAt, Option.some.injEq] at hs hc
        subst hs hc
        exact hwfu.2.2
    | activatedResLoan =>
        simp only [Value.actStored, Value.childAt, Option.some.injEq] at hs hc
        subst hs hc
        exact hwfu.2.2.2
    | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
      | ifThenElse => simp [Value.actStored] at hs
  exact BC.SubtypeTF.fieldDescTr_m457I hD _ _ (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    (hsR.read_toBC hrn) hfwf (BC.Subtype.toTransFree hD hfwf hty)

/-- The stored type of an activated node names only lifetimes of the node's BC view. -/
theorem Value.actStored_lifetimes_m473A {u : Value} {τ_s : BC.Ty} (hs : u.actStored = some τ_s) :
    τ_s.lifetimes ⊆ u.toBC.lifetimes := by
  cases u with
  | activatedResBorrow =>
      simp only [Value.actStored, Option.some.injEq] at hs
      subst hs
      intro x hx
      simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
  | activatedResLoan =>
      simp only [Value.actStored, Option.some.injEq] at hs
      subst hs
      intro x hx
      simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hs

/-- The stored type of a well-formed activated node is well formed. -/
theorem Value.actStored_tyWf_m473A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {u : Value} {τ_s : BC.Ty} (hs : u.actStored = some τ_s)
    (hwfu : u.WellFormed D Δ Γh Α ad) : τ_s.WellFormed D Δ.toBC := by
  cases u with
  | activatedResBorrow =>
      simp only [Value.actStored, Option.some.injEq] at hs
      subst hs
      obtain ⟨hc, hp, hf, -, hb⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hwfu.1
      exact BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨.symm hc, hf, hp, hb⟩
  | activatedResLoan =>
      simp only [Value.actStored, Option.some.injEq] at hs
      subst hs
      obtain ⟨-, -, -, -, hf, -, hb⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwfu.2.1
      exact BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hf, hb⟩
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
    | ifThenElse => simp [Value.actStored] at hs

/-- Proof-only (round m473A): **`BC.SubtypeTF.ReachedMBTr_m460A` with the RightForget outcome
    tracked** — its target `mut_loan ρ τ'` is a tracked target of `τ` along `P`. -/
def BC.SubtypeTF.ReachedMBTrR_m473A (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (Α : BC.LftSet) (σ τ : BC.Ty) (P : BC.PathElems) (u : BC.Ty) : Prop :=
  (∃ (A : BC.Ty) (Α' : BC.LftSet), BC.SubtypeTF D Δ Γ Α' u (.bot A) ∧
    ∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' → BC.SubtypeTF D Δ Γ Α' w (.bot A) →
      BC.SubtypeTF D Δ Γ Α σ' τ) ∨
  (∃ (ρ : Option Lifetime) (τ' : BC.Ty) (Α' : BC.LftSet), ¬ BC.LftDead Γ ρ ∧
    BC.SubtypeTF D Δ (Γ.killOpt ρ) Α' u τ' ∧ BC.Forgettable D Δ Γ Α' true u ∧
    BC.Ty.TgtAlong_m457I D τ P (.mutLoan (BC.LftVar.ofOpt ρ) τ') ∧
    ∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' →
      BC.SubtypeTF D Δ Γ Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') → BC.SubtypeTF D Δ Γ Α σ' τ) ∨
  (∃ (t : BC.Ty) (Α' : BC.LftSet), BC.SubtypeTF.DescTgt_m186B D Δ τ t ∧
    (∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' → BC.SubtypeTF D Δ Γ Α' w t →
      BC.SubtypeTF D Δ Γ Α σ' τ) ∧
    ((∃ (β : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow β τ' ∧ BC.LftDead Γ β) ∧
      BC.Forgettable D Δ Γ Α' false u ∧ BC.Compat D u t)) ∨
  (∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty) (Α' : BC.LftSet),
    BC.SubtypeTF D Δ Γ Α' u (.mutBorrow β τ'_p τ'_c) ∧
    BC.SubtypeTF.DescTgt_m186B D Δ τ (.mutBorrow β τ'_p τ'_c) ∧
    BC.Ty.TgtAlong_m457I D τ P (.mutBorrow β τ'_p τ'_c) ∧ BC.LftSet.ArlBound Γ Α τ Α' ∧
    (∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' →
      BC.SubtypeTF D Δ Γ Α' w (.mutBorrow β τ'_p τ'_c) → BC.SubtypeTF D Δ Γ Α σ' τ))

/-- **The target peels at a reached mutable borrow, tracked, RightForget included** (round m473A;
    `BC.SubtypeTF.reachedMBTr_m460A` with the tracking also kept in the RightForget outcome). -/
theorem BC.SubtypeTF.reachedMBTrR_m473A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {σ τ : BC.Ty} {P : BC.PathElems} {a : Option Lifetime} {p c : BC.Ty} :
    ∀ (m : Nat) {Α' : BC.LftSet} {t : BC.Ty}, t.size < m →
      BC.SubtypeTF D Δ Γ Α' (.mutBorrow a p c) t → BC.SubtypeTF.DescTgt_m186B D Δ τ t →
      BC.Ty.TgtAlong_m457I D τ P t → BC.LftSet.ArlBound Γ Α τ Α' →
      (∀ w σ', BC.Ty.LoanReplaceFP σ P (.mutBorrow a p c) w σ' →
        BC.SubtypeTF D Δ Γ Α' w t → BC.SubtypeTF D Δ Γ Α σ' τ) →
      BC.SubtypeTF.ReachedMBTrR_m473A D Δ Γ Α σ τ P (.mutBorrow a p c) := by
  intro m
  induction m with
  | zero =>
      intro Α' t ht
      exact absurd ht (Nat.not_lt_zero _)
  | succ m ih =>
  intro Α' t ht h htg hT hB hrb
  have h₀ := h
  cases h with
  | refl he =>
      subst he
      exact .inr (.inr (.inr ⟨a, p, c, Α', h₀, htg, hT, hB, hrb⟩))
  | mutBorrow _ h1 =>
      subst h1
      exact .inr (.inr (.inr ⟨_, _, _, Α', h₀, htg, hT, hB, hrb⟩))
  | mutBorrowDeadRight h1 =>
      subst h1
      exact .inr (.inr (.inr ⟨_, _, _, Α', h₀, htg, hT, hB, hrb⟩))
  | shrBorrowDeadRight h1 hd hf hcomp =>
      subst h1
      exact .inr (.inr (.inl ⟨_, Α', htg, hrb, ⟨_, _, rfl, hd⟩, hf, hcomp⟩))
  | bot h0 h1 =>
      subst h0 h1
      exact .inl ⟨_, Α', h₀, hrb⟩
  | @mutLoanRightForget _ _ _ _ ρ _ τ' h0 h1 hsub hf =>
      subst h0 h1
      by_cases hρ : BC.LftDead Γ ρ
      · rw [BC.LftCtx.kill_eq_of_dead hρ] at hsub
        have hlt : τ'.size < m := by
          simp only [BC.Ty.size] at ht
          omega
        exact ih hlt hsub (htg.trans .mutLoan) (hT.append_nil (.peelMut .nil)) hB
          fun w σ' hr hw => hrb w σ' hr (.mutLoanRight rfl rfl hw)
      · exact .inr (.inl ⟨ρ, τ', Α', hρ, hsub, hf,
          by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hT, fun w σ' hr hw => hrb w σ' hr
          (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hw)⟩)
  | @mutLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [BC.Ty.size] at ht
        omega
      exact ih hlt hsub (htg.trans .mutLoan) (hT.append_nil (.peelMut .nil)) hB
        fun w σ' hr hw => hrb w σ' hr (.mutLoanRight rfl rfl hw)
  | @shrLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [BC.Ty.size] at ht
        omega
      refine ih hlt hsub (htg.trans .shrLoan) (hT.append_nil (.peelShr .nil))
        (hB.insert_of_mem_m457I fun z hz => hT.lifetimes_subset ?_)
        fun w σ' hr hw => hrb w σ' hr (.shrLoanRight rfl rfl hw)
      subst hz
      simp [BC.Ty.lifetimes]
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
      subst h1
      have hlt : BC.Ty.size (.mutLoan (β >>= fun b => pure (BC.LftVar.free b)) τ_f) < m := by
        simp only [BC.Ty.size] at ht ⊢
        omega
      exact ih hlt hsub (htg.trans .resLoan) (hT.append_nil (.peelRes .nil)) hB
        fun w σ' hr hw => hrb w σ' hr (.resLoanRight rfl hd hc₁ hc₂ hw hw₁ hw₂)
  | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub hwτ =>
      subst h1
      have hlt : BC.Ty.size (.mutBorrow β τ_f τ_p) < m := by
        simp only [BC.Ty.size] at ht ⊢
        omega
      exact ih hlt hsub (htg.trans .resBorrow) (hT.append_nil (.peelRB .nil)) hB
        fun w σ' hr hw => hrb w σ' hr (.resBorrowRight rfl hw hwτ)
  | _ => simp only [reduceCtorEq] at *

/-- **The activated leaf's BC data** (round m473A, R8b; the activated twin of
    `Env.chainNormDataL_m460A`): at a well-formed activated node `u` (index `Α`, stored type
    `τ_s`, content `c`), `M` (view `a`) read along the `SLPathFP` path `Q` of `c`, under the
    goodness facts of VIS-NO-HBV (`hGI` at `u`'s index, `hGF` at `τ_s`'s lifetimes, `hnone`) and
    with every live lifetime below `a` in `Hd`:
    * the content with `M` NORMED re-checks against `τ_s` at `Α` (ActNORM's data); or
    * the TRACKED descent ends at a prefix node judgement (`BC.SubtypeTF.ArlPreJ`) with its
      rebuild; or
    * after the target peels at `M`, `M`'s view is judged by such a node judgement (Subtype-Bot,
      RightForget at a live region — then TRACKED, its region a lifetime of `τ_s` —, Dead-Right at
      a borrow target, with its `DescTgt_m186B`).
    The tracked HID-BELOW-VIEW is refuted by `Env.visNoHbv_core_m457I`. -/
theorem Env.actNormDataL_m473A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Hd : Lifetime → Prop} (hD : D.WellFormed) {Α : BC.LftSet} {ad : Bool} {u c : Value}
    {τ_s : BC.Ty} (hwfu : u.WellFormed D Δ Γh Α ad) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) {Q : PathElems} {Q' : BC.PathElems} (hsQ : c.SLPathFP Q Q')
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrM : Read c Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hlive : ∀ γ ∈ Γh.live, BC.LftLe Γh (some γ) (some a) → Hd γ)
    (hGI : ∀ μ ∈ Α, ∀ γ, Hd γ → BC.LftLe Γh (some γ) (some a) → ¬ BC.LftLe Γh (some γ) μ)
    (hGF : ∀ l ∈ τ_s.lifetimes, ∀ γ, Hd γ → BC.LftLe Γh (some γ) (some a) →
      ¬ BC.LftLe Γh (some γ) (some l))
    (hnone : ∀ γ, Hd γ → ¬ BC.LftLe Γh (some γ) none) :
    (∃ c', Write c Q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) c' ∧
      BC.Subtype D Δ.toBC Γh Α c'.toBC τ_s) ∨
    (∃ (P₁ P₂ : BC.PathElems) (u₁ t : BC.Ty) (Α' : BC.LftSet), Q' = P₁ ++ P₂ ∧
      BC.Ty.LoanAtFP c.toBC P₁ u₁ ∧ BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' u₁ t ∧
      BC.SubtypeTF.DescTgt_m186B D Δ.toBC τ_s t ∧ BC.Ty.TgtAlong_m457I D τ_s P₁ t ∧
      ∀ w' σ', BC.Ty.LoanReplaceFP c.toBC P₁ u₁ w' σ' → BC.SubtypeTF D Δ.toBC Γh Α' w' t →
        BC.SubtypeTF D Δ.toBC Γh Α σ' τ_s) ∨
    (∃ (t : BC.Ty) (Α' : BC.LftSet),
      ((∃ A, t = .bot A) ∨ (∃ (ρ : Option Lifetime) (τ' : BC.Ty),
          t = .mutLoan (BC.LftVar.ofOpt ρ) τ' ∧ BC.Ty.TgtAlong_m457I D τ_s Q' t) ∨
        (BC.SubtypeTF.DescTgt_m186B D Δ.toBC τ_s t ∧
          ((∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow β τ'_p τ'_c) ∨
            ∃ (β : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow β τ'))) ∧
      BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC t ∧
      ∀ w' σ', BC.Ty.LoanReplaceFP c.toBC Q' (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC
          w' σ' → BC.SubtypeTF D Δ.toBC Γh Α' w' t →
        BC.SubtypeTF D Δ.toBC Γh Α σ' τ_s) := by
  have hres := Value.actDescTr_of_wf_m470I hD hwfu hs hc hsQ hrM
  have hfty : τ_s.WellFormed D Δ.toBC := Value.actStored_tyWf_m473A hs hwfu
  have hto : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC =
      .mutBorrow (some a : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  have hton : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC =
      .mutBorrow (none : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  rcases hres with ⟨t, Β, hsub, ht, hTt, hB, -, hr⟩ |
    ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hTt, hB, -, hr⟩
  · rw [hto] at hsub hr ⊢
    rcases BC.SubtypeTF.reachedMBTrR_m473A _ (Nat.lt_succ_self t.size) hsub ht hTt hB hr with
      ⟨A, Β', hjb, hrbb⟩ | ⟨ρ, τ', Β', hρ, hkill, hfg, hTr, hrbr⟩ |
        ⟨t', Β', hdt, hrb', ⟨β, τ', rfl, hd⟩, hf, hcm⟩ | ⟨β, P, C, Β', hjc, htg', hT', hB', hrb'⟩
    · exact .inr (.inr ⟨.bot A, Β', .inl ⟨A, rfl⟩, .inl ⟨A, rfl, hjb⟩, hrbb⟩)
    · exact .inr (.inr ⟨.mutLoan (BC.LftVar.ofOpt ρ) τ', Β', .inr (.inl ⟨ρ, τ', rfl, hTr⟩),
        .inr (.inl ⟨ρ, τ', rfl, hρ, hkill, hfg⟩), hrbr⟩)
    · exact .inr (.inr ⟨_, Β', .inr (.inr ⟨hdt, .inr ⟨β, τ', rfl⟩⟩),
        .inr (.inr ⟨.inr ⟨β, τ', rfl, hd⟩, hf, hcm⟩), hrb'⟩)
    · have hPwf : P.WellFormed D Δ.toBC :=
        (BC.Ty.WellFormed.mutBorrow_iff.mp (htg'.1 hD hfty)).2.1
      rcases BC.SubtypeTF.reachedCongr_m413B hjc hPwf hlive with hbv | ⟨hβ, hf, hcomp⟩ | hN
      · exact (Env.visNoHbv_core_m457I (D := D) (Δ := Δ.toBC) (σ := c.toBC) (P := Q')
          (u := .mutBorrow (some a : Option Lifetime) τ_p w.toBC) hGI hGF hnone
          ⟨β, P, C, Β', hjc, htg', hT', hB', hrb', hbv⟩).elim
      · exact .inr (.inr ⟨_, Β', .inr (.inr ⟨htg', .inl ⟨β, P, C, rfl⟩⟩),
          .inr (.inr ⟨.inl ⟨β, P, C, rfl, hβ⟩, hf, hcomp⟩), hrb'⟩)
      · obtain ⟨c', hW⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
        have hrep := hsQ.write_toBC hrM hW
        rw [hto, hton] at hrep
        exact .inl ⟨c', hW, (hrb' _ _ hrep hN).toSubtype⟩
  · exact .inr (.inl ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hTt, hr⟩)

end BorrowCheck.LLBCA
