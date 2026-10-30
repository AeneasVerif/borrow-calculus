module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.HiddenWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargePreserve

@[expose] public section

/-! # Enlarging the cyclic sets a `.deref β` walk jumps through

The rules SharedBorrow-Borrow and SharedBorrow-Loan start with a prefix
`Γ ⊢ Ω ≈_cyclic Ω₁`. This module builds that prefix for a walk at `.deref β`
started at a `HiddenWrapSite`: every cyclic pair whose jump
(PlaceProj-CyclicMutableLoan / PlaceProj-CyclicReservedBorrow) the walk takes
gets added to its stored set, in walk order, the anchor witness `x` of the site
(a live member of the pair's anchor index with `β ≤ x`), rather than `β` itself:
`x` is *kept* at the anchor, so it is covered there without any further witness,
and the simulation invariant is preserved; in the enlarged environment the end of
the walk is again a site, `β ≤ x` with `x` in the jumped set. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem Env.SimInvariant.wellFormedAndLive {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (h : Env.SimInvariant D Δ Γ [] Ω) :
    Env.WellFormedAndLive D Δ Γ Ω := by
  obtain ⟨⟨hwfHeld, -, -⟩, -, -⟩ := h
  simpa [Env.consAnonList] using hwfHeld

/-- At a site, `β` lies below a live member of the environment-level index. -/
theorem HiddenWrapSite.alphaAt {Γ : LftCtx} {Ω : Env} {β : Lifetime} {π : Path}
    {v : Value} (hs : HiddenWrapSite Γ Ω β π v) :
    ∃ x ∈ Ω.alphaAt Γ π, BC.LftLe Γ (some β) x ∧ ¬ BC.LftDead Γ x := by
  obtain ⟨root, hlook, -, hj⟩ := hs
  unfold Env.alphaAt
  rw [hlook]
  exact hj

private theorem insert_live {Γ : LftCtx} {β : Lifetime} (hβ : BC.LftLive Γ β)
    {Α : BC.LftSet} (hΑ : ∀ γ ∈ Α, BC.LftLiveOpt Γ γ) :
    ∀ γ ∈ insert (some β) Α, BC.LftLiveOpt Γ γ := by
  intro γ hγ
  rcases Finset.mem_insert.mp hγ with h | h
  · subst h
    simpa [BC.LftLiveOpt] using hβ
  · exact hΑ γ h

/-- The added anchor witness `a` is a live member kept at the anchor index `X`. -/
private theorem insert_cover {Γ : LftCtx} {a : Lifetime} {Α X : BC.LftSet}
    (ha : some a ∈ X) (hlive : BC.LftLive Γ a) :
    ∀ γ, some γ ∈ insert (some a) Α → some γ ∉ Α → some γ ∈ X ∧ BC.LftLive Γ γ := by
  intro γ hγ hn
  rcases Finset.mem_insert.mp hγ with h | h
  · cases h
    exact ⟨ha, hlive⟩
  · exact (hn h).elim

private theorem insert_site {Γ : LftCtx} {β a : Lifetime} (hle : BC.LftLe Γ (some β) (some a))
    (hlive : BC.LftLive Γ a) {Α : BC.LftSet} :
    ∃ γ ∈ insert (some a) Α, BC.LftLe Γ (some β) γ ∧ ¬ BC.LftDead Γ γ :=
  ⟨some a, Finset.mem_insert_self _ _, hle, hiddenWrap_notDead (BC.LftLe.refl rfl) hlive⟩

/-- The anchor witness of a site is a nonempty live lifetime. -/
private theorem witness_live {Γ : LftCtx} {x : Option Lifetime} (hx : ¬ BC.LftDead Γ x) :
    ∃ a, x = some a ∧ BC.LftLive Γ a := by
  cases x with
  | none => exact (hx .empty).elim
  | some a =>
      refine ⟨a, rfl, ?_⟩
      by_contra hn
      exact hx (.mem hn)

/-- EnlargeCyclicSets-Mutable adding a live member `a` of the anchor index of the
    pair's cyclic mutable loan: the invariant is preserved and the borrow now stores
    the enlarged set. -/
theorem enlargeWalk_mutStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {a : Lifetime} (hlive : BC.LftLive Γ a) {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α β_b : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value}
    {τ_s : List BC.Value} {v_c : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s))
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (ha : some a ∈ Ω.alphaAt Γ π_l) :
    ∃ Ω' v'_c, DirectEnlargeCyclicSets Γ Ω Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      EnvRead Ω' π_b (.cyclicMutBorrow ℓ (insert (some a) Α_c) β_b τ_p_0 τ_p τ_c_0 τ_c v'_c) ∧
      v_c.eraseCyclicSets = v'_c.eraseCyclicSets := by
  have hwf := hinv.wellFormedAndLive
  have hvalid := insert_live hlive (hwf.allLive_of_envRead hl).2.1
  have hsub : Α_c ⊆ insert (some a) Α_c := Finset.subset_insert _ _
  obtain ⟨Ω₁, hwb⟩ := hb.write_exists
    (new := .cyclicMutBorrow ℓ (insert (some a) Α_c) β_b τ_p_0 τ_p τ_c_0 τ_c v_c)
  have hl₁ := hwb.enlargeMut_loan_read hb hl
  obtain ⟨Ω', hwl⟩ := hl₁.write_exists
    (new := .cyclicMutLoan vis ℓ (insert (some a) Α_c) α τ_f τ_s)
  obtain ⟨hinv', -⟩ := DirectEnlargeCyclicSets.mutable_preserves_simInvariant
    hb hl hsub hvalid hwb hwl hinv (insert_cover ha hlive)
  have hd := DirectEnlargeCyclicSets.mutable hb hl hsub hvalid hwb hwl
  obtain ⟨x, hx, hxe⟩ := hb.cyclicSetsEq hd.cyclicSetsEq
  obtain ⟨Α₂, u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets hxe.symm
  have hA := hinv'.wellFormedAndLive.toWellFormed.cyclicSetsAgree.1 hwl.read_written hx
  subst hA
  simp only [Value.eraseCyclicSets, Value.cyclicMutBorrow.injEq] at hxe
  exact ⟨Ω', u, hd, hinv', hx, hxe.2.2.2.2.2.2.2⟩

/-- EnlargeCyclicSets-Reserved adding a live member `a` of the anchor index
    `filterLe β₀` of the pair's cyclic reserved borrow: the invariant is preserved and
    the loan now stores the enlarged set. -/
theorem enlargeWalk_resStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {a : Lifetime} (hlive : BC.LftLive Γ a) {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ βl : Lifetime} {β_b : Option Lifetime}
    {τ_f τ_b_0 τ_b τ_p : BC.Value} {τ_s τ'_s : List BC.Value} {v_c : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ βl τ_f τ_s v_c))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s))
    (ha : some a ∈ BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π_b))
    (hnv : PathElem.var ∉ π_b.projs) :
    ∃ Ω' v'_c, DirectEnlargeCyclicSets Γ Ω Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      EnvRead Ω' π_l (.cyclicResLoan vis ℓ (insert (some a) Α_c) β₀ βl τ_f τ_s v'_c) ∧
      v_c.eraseCyclicSets = v'_c.eraseCyclicSets := by
  have hwf := hinv.wellFormedAndLive
  have hvalid := insert_live hlive (hwf.allLive_of_envRead hb).2.2.1
  have hsub : Α_c ⊆ insert (some a) Α_c := Finset.subset_insert _ _
  obtain ⟨Ω₁, hwl⟩ := hl.write_exists
    (new := .cyclicResLoan vis ℓ (insert (some a) Α_c) β₀ βl τ_f τ_s v_c)
  have hb₁ := hwl.enlargeRes_borrow_read hl hb
  obtain ⟨Ω', hwb⟩ := hb₁.write_exists
    (new := .cyclicResBorrow ℓ (insert (some a) Α_c) β₀ β_b τ_b_0 τ_b τ_p τ'_s)
  obtain ⟨hinv', -⟩ := DirectEnlargeCyclicSets.reserved_preserves_simInvariant
    hl hb hsub hvalid hwl hwb hinv (fun γ hγ hn =>
      ⟨(insert_cover ha hlive γ hγ hn).1, (insert_cover ha hlive γ hγ hn).2, hnv⟩)
  have hd := DirectEnlargeCyclicSets.reserved hl hb hsub hvalid hwl hwb
  obtain ⟨x, hx, hxe⟩ := hl.cyclicSetsEq hd.cyclicSetsEq
  obtain ⟨Α₂, u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets hxe.symm
  have hA := hinv'.wellFormedAndLive.toWellFormed.cyclicSetsAgree.2 hx hwb.read_written
  subst hA
  simp only [Value.eraseCyclicSets, Value.cyclicResLoan.injEq] at hxe
  exact ⟨Ω', u, hd, hinv', hx, hxe.2.2.2.2.2.2.2⟩

/-- **Enlarging along a `.deref β` walk.** Replay a walk of `Ω` at `.deref β` in
    an environment `Ω_i` equal to `Ω` up to stored cyclic sets, started at a site
    of `Ω_i`: at each cyclic jump, `β` is added to the jumped pair's set (it is
    covered at the anchor, which the walk prefix makes a site). The result is an
    enlargement `Γ ⊢ Ω_i ≈_cyclic Ω_f` preserving the simulation invariant, at
    the end of which the walk's output position is a site. -/
theorem PlaceEval.enlargeWalk {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {β : Lifetime} (hβ : BC.LftLive Γ β) {π π' : Path} {v w : Value} {P : Projs}
    {k : Capa} (h : PlaceEval Γ Ω π v P k w π') (hk : k = .deref β) :
    ∀ {Ω_i : Env} {v₁ : Value}, Env.CyclicSetsEq Ω Ω_i →
      Env.SimInvariant D Δ Γ [] Ω_i → v.eraseCyclicSets = v₁.eraseCyclicSets →
      HiddenWrapSite Γ Ω_i β π v₁ →
      ∃ Ω_f w₁, EnlargeCyclicSets Γ Ω_i Ω_f ∧ Env.SimInvariant D Δ Γ [] Ω_f ∧
        Env.CyclicSetsEq Ω Ω_f ∧ HiddenWrapSite Γ Ω_f β π' w₁ ∧
        w.eraseCyclicSets = w₁.eraseCyclicSets := by
  induction h with
  | base hP hv =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hv
      exact ⟨Ω_i, v₁, EnlargeCyclicSets.refl, hinv, hΩ, hs, he⟩
  | ifThenElse hsrc _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      obtain ⟨u, rfl, hu⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he.symm
      exact ih hk hΩ hinv hu.symm
        (hs.step (.ifThenElse .base) (fun _ h => by simpa [Value.alphaAt] using h))
  | derefBox hsrc hP _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      subst hP
      obtain ⟨u, rfl, hu⟩ := Value.eq_box_of_eraseCyclicSets he.symm
      exact ih hk hΩ hinv hu.symm
        (hs.step (.box .base) (fun _ h => by simpa [Value.alphaAt] using h))
  | derefMutBorrow _ _ hk' _ _ =>
      subst hk
      rcases hk' with h | h | h
      · cases h
      · cases h
      · cases h
  | derefMutBorrowDerefCapa hsrc hP hkγ hle _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      subst hP
      subst hk
      cases hkγ
      obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
      exact ih rfl hΩ hinv hu.symm (hs.step (.mutBorrow .base) (fun _ h => by
        simpa [Value.alphaAt] using hiddenWrap_mem_filterLe hβ hle h))
  | @derefShrBorrow π₀ πl π₂ v₀ vl v₂ ℓ α₀ τ₀ α βl τ vis P' k₀ hsrc hsl hk' _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      subst hk
      have hle : BC.LftLe Γ (some β) (some α₀) := by
        rcases hk' with h | ⟨γ, h, hγ⟩
        · cases h
        · cases h
          exact hγ
      have hv₁ := Value.eq_shrBorrow_of_eraseCyclicSets he.symm
      subst hv₁
      have hwf := hinv.wellFormedAndLive
      obtain ⟨x, hx, hxe⟩ := hsl.cyclicSetsEq hΩ
      obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets hxe.symm
      obtain ⟨πl', vis', βl', vl', hsl', hα₀l, -⟩ :=
        hwf.sharedBorrowLinked_of_envRead hs.envRead (Read.base rfl rfl)
      have hπ := hwf.toWellFormed.slUnique hx hsl'
      rw [hπ] at hsl'
      have hdet := EnvRead.det hx hsl'
      injection hdet with hvis hℓ hβl hvl
      subst hβl
      exact ih rfl hΩ hinv hu.symm
        (hiddenWrapSite_enterLoan_read hwf hβ hx (BC.LftLe.trans hle hα₀l))
  | enterSharedLoan hsrc hk' _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he.symm
      exact ih hk hΩ hinv hu.symm (hs.step (.shrLoan .base) (fun _ h => by
        obtain ⟨γ, hγ, hle, hnd⟩ := h
        refine ⟨γ, ?_, hle, hnd⟩
        simp only [Value.alphaAt]
        split
        · exact Finset.mem_insert_of_mem hγ
        · exact hγ))
  | enterVirtualMutLoan hsrc hk' _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      obtain ⟨u, rfl, hu⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he.symm
      exact ih hk hΩ hinv hu.symm (hs.step (.virtualMutLoan .base) (fun _ h => by
        simpa [Value.alphaAt] using h))
  | enterFakeMutLoan hsrc _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he.symm
      exact ih hk hΩ hinv hu.symm
        (hs.step (.fakeMutLoan .base) (fun _ h => by simpa [Value.alphaAt] using h))
  | cyclicMutLoan hsrc hb _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      obtain ⟨Α₁, rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he.symm
      obtain ⟨x, hx, hxe⟩ := hb.cyclicSetsEq hΩ
      obtain ⟨Α₂, u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets hxe.symm
      have hA := hinv.wellFormedAndLive.toWellFormed.cyclicSetsAgree.1 hs.envRead hx
      subst hA
      simp only [Value.eraseCyclicSets, Value.cyclicMutBorrow.injEq] at hxe
      obtain ⟨y, hy, hβy, hyd⟩ := hs.alphaAt
      obtain ⟨a, rfl, hlive⟩ := witness_live hyd
      obtain ⟨Ω₁, u₁, hd, hinv₁, hb₁, hu₁⟩ :=
        enlargeWalk_mutStep hlive hinv hs.envRead hx hy
      obtain ⟨Ω_f, w₁, hen, hinv_f, hΩ_f, hs_f, hw⟩ :=
        ih hk (hΩ.trans hd.cyclicSetsEq) hinv₁ (hxe.2.2.2.2.2.2.2.trans hu₁)
          (hiddenWrapSite_cyclicMutBorrow hb₁ (insert_site hβy hlive))
      exact ⟨Ω_f, w₁, (EnlargeCyclicSets.single hd).trans hen, hinv_f, hΩ_f, hs_f, hw⟩
  | enterVirtualBottom hsrc _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      obtain ⟨u, rfl, hu⟩ := Value.eq_bot_of_eraseCyclicSets he.symm
      exact ih hk hΩ hinv hu.symm
        (hs.step (.bot .base) (fun _ h => by simpa [Value.alphaAt] using h))
  | enterActivatedResBorrow hsrc _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he.symm
      exact ih hk hΩ hinv hu.symm (hs.step (.activatedResBorrow .base) (fun _ h => by
        simpa [Value.alphaAt] using h))
  | @cyclicResBorrow π₀ πl π₂ v₀ v_c₀ v₂ visl ℓ Α_c β₀ βl β_b τ_f τ_b_0 τ_b τ_p τs τs' P₀ Q₀ k₀
      hsrc hP hk' hcrl _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      subst hP
      subst hk
      have hle : BC.LftLe Γ (some β) (some β₀) := by
        rcases hk' with h | h | h | ⟨γ, h, hγ⟩
        · cases h
        · cases h
        · cases h
        · cases h
          exact hγ
      obtain ⟨Α₁, rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he.symm
      obtain ⟨x, hx, hxe⟩ := hcrl.cyclicSetsEq hΩ
      obtain ⟨Α₂, u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets hxe.symm
      have hA := hinv.wellFormedAndLive.toWellFormed.cyclicSetsAgree.2 hx hs.envRead
      subst hA
      simp only [Value.eraseCyclicSets, Value.cyclicResLoan.injEq] at hxe
      obtain ⟨y, hy, hβy, hyd⟩ := hiddenWrap_mem_filterLe hβ hle hs.alphaAt
      obtain ⟨a, rfl, hlive⟩ := witness_live hyd
      have hnv : PathElem.var ∉ π₀.projs := by
        -- TODO(exadt-w3): a `.deref β` place walk never reaches a cyclic reserved borrow inside
        -- a type-variable payload. Places do not project through `.var`, and the cyclic jumps
        -- (cyclic mutable loan to its borrow, cyclic reserved borrow to its loan) land on an
        -- ancestor of their source, so only the SharedBorrow jump to its shared loan can enter a
        -- payload. Not derivable from the frozen-payload fact: Moveable-MutableBorrow (and BC
        -- `moveable`) puts no condition on the borrowed content, so a mutable borrow whose
        -- content holds a shared loan `ℓ` with a live shared borrow outside appears movable into
        -- a generic argument (candidate counterexample, not checked end to end); a callee
        -- reaching that shared borrow (through another argument) then walks into the payload,
        -- whose frozen lifetimes do not contradict a live `β`. So `.var ∉ π₀.projs` (needed by
        -- `enlargeWalk_resStep`) may fail, and an invariant excluding such links would be
        -- violated by that call. Missing (decision):
        -- the cover condition of EnlargeCyclicSets-Reserved
        -- (`Env.outerSharedLoans_alphaAt_of_noVar`) extended to anchor walks entering a
        -- payload, or a restriction of Op-Move/the call rules excluding the scenario.
        exact sorry
      obtain ⟨Ω₁, u₁, hd, hinv₁, hl₁, hu₁⟩ :=
        enlargeWalk_resStep hlive hinv hx hs.envRead hy hnv
      obtain ⟨Ω_f, w₁, hen, hinv_f, hΩ_f, hs_f, hw⟩ :=
        ih rfl (hΩ.trans hd.cyclicSetsEq) hinv₁ (hxe.2.2.2.2.2.2.2.trans hu₁)
          (hiddenWrapSite_cyclicResLoan hl₁ (insert_site hβy hlive))
      exact ⟨Ω_f, w₁, (EnlargeCyclicSets.single hd).trans hen, hinv_f, hΩ_f, hs_f, hw⟩
  | @enterReservedLoan π₀ π₂ v₀ v_c v₂ res vis ℓ α₀ β₀ α βr τ_p τ_f τs P k₀
      hsrc hk' _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      subst hk
      have hle : BC.LftLe Γ (some β) (some α₀) := by
        rcases hk' with h | h | h | ⟨γ, h, hγ⟩
        · cases h
        · cases h
        · cases h
        · cases h
          exact hγ
      obtain ⟨u, rfl, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he.symm
      exact ih rfl hΩ hinv hu.symm (hs.step (.resLoan .base) (fun _ h => by
        simpa [Value.alphaAt] using hiddenWrap_mem_filterLe hβ hle h))
  | enterActivatedResLoan hsrc _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he.symm
      exact ih hk hΩ hinv hu.symm (hs.step (.activatedResLoan .base) (fun _ h => by
        simpa [Value.alphaAt] using h))
  | enterGhost hsrc _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      obtain ⟨u, rfl, hu⟩ :=
        Value.eq_ghost_of_eraseCyclicSets (by simpa only [Value.eraseCyclicSets] using he.symm)
      exact ih hk hΩ hinv hu.symm (hs.step (.ghost .base) (fun _ h => by
        simpa [Value.alphaAt] using h))
  | fieldTuple hsrc hget hP _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      subst hP
      obtain ⟨us, rfl, hus⟩ := Value.eq_tuple_of_eraseCyclicSets he.symm
      obtain ⟨u, hu, hue⟩ := Values.getElem?_eraseCyclicSets hus hget
      exact ih hk hΩ hinv hue (hs.step (.tuple hu .base) (fun _ h => by
        simpa [Value.alphaAt, hu] using h))
  | fieldAdt hsrc hget hP _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      subst hP
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he.symm
      obtain ⟨u, hu, hue⟩ := Values.getElem?_eraseCyclicSets hus hget
      exact ih hk hΩ hinv hue (hs.step (.adt hu .base) (fun _ h => by
        simpa [Value.alphaAt, hu] using h))

end BorrowCheck.LLBCA

end
