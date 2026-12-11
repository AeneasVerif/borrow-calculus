module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.HiddenWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargePreserve

@[expose] public section

/-! # Enlarging the cyclic sets a `.deref β` walk jumps through

The rules SharedBorrow-Borrow and SharedBorrow-Loan start with a prefix
`Γ ⊢ Ω ≈_cyclic Ω₁`. This module builds that prefix for a walk at `.deref β`
started at a `HiddenWrapSite`: every cyclic pair whose jump
(PlaceProj-CyclicMutableLoan / PlaceProj-CyclicReservedBorrow) the walk takes
gets `β` added to its stored set, in walk order. Each added `β` is covered at
the pair's anchor because the walk prefix up to the anchor is a site, so the
simulation invariant is preserved; in the enlarged environment the end of the
walk is again a site. -/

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
    {Α : BC.LftSet} (hΑ : ∀ γ ∈ Α, BC.LftValid Γ γ) :
    ∀ γ ∈ insert (some β) Α, BC.LftValid Γ γ := by
  intro γ hγ
  rcases Finset.mem_insert.mp hγ with h | h
  · subst h
    exact BC.LftValid_some.mpr hβ
  · exact hΑ γ h

private theorem insert_cover {Γ : LftCtx} {β : Lifetime} {Α X : BC.LftSet}
    (hcov : ∃ x ∈ X, BC.LftLe Γ (some β) x ∧ ¬ BC.LftDead Γ x) :
    ∀ γ, some γ ∈ insert (some β) Α → some γ ∉ Α →
      ∃ x ∈ X, BC.LftLe Γ (some γ) x ∧ ¬ BC.LftDead Γ x := by
  intro γ hγ hn
  rcases Finset.mem_insert.mp hγ with h | h
  · cases h
    exact hcov
  · exact (hn h).elim

private theorem insert_site {Γ : LftCtx} {β : Lifetime} (hβ : BC.LftLive Γ β)
    {Α : BC.LftSet} :
    ∃ γ ∈ insert (some β) Α, BC.LftLe Γ (some β) γ ∧ ¬ BC.LftDead Γ γ :=
  ⟨some β, Finset.mem_insert_self _ _, BC.LftLe.refl,
    hiddenWrap_notDead (BC.LftLe.refl) hβ⟩

private theorem Values.getElem?_eraseCyclicSets' {us vs : List Value}
    (h : Values.eraseCyclicSets us = Values.eraseCyclicSets vs) {i : Nat} {v : Value}
    (hv : vs[i]? = some v) :
    ∃ u, us[i]? = some u ∧ v.eraseCyclicSets = u.eraseCyclicSets := by
  rw [Values.eraseCyclicSets_eq_map, Values.eraseCyclicSets_eq_map] at h
  have hi := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, hv, Option.map_some] at hi
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp hi
  exact ⟨u, hu, he.symm⟩

/-- The stored set of a cyclic mutable loan or cyclic reserved borrow is valid in
    `Γ ∪ {hidden(Ω), ∅}`, where EnlargeCyclicSets checks the enlarged set. -/
theorem Env.SimInvariant.cyclicSet_live {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) {π : Path} {v : Value}
    {Α_c : BC.LftSet} (hread : EnvRead Ω π v)
    (hv : (∃ vis ℓ α τ_f τ_s, v = .cyclicMutLoan vis ℓ Α_c α τ_f τ_s) ∨
      ∃ ℓ β₀ β_b τ_b_0 τ_b τ_p τ_s, v = .cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ_s) :
    ∀ γ ∈ Α_c, BC.LftValid (Env.hctx Γ Ω) γ := by
  have hal := hinv.wellFormedAndLive.allLive
  unfold Env.AllValidLifetimes at hal
  simp only [Value.AllValidLifetimes.hctx_iff] at hal
  have hvv : v.AllValidLifetimes (Env.hctx Γ Ω) := by
    cases hread with
    | base hlook hinner =>
        obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
        exact Value.AllValidLifetimes.read (Value.AllValidLifetimes.hctx_iff.mpr (hal (b, _) hmem))
          hinner
  rcases hv with ⟨vis, ℓ, α, τ_f, τ_s, rfl⟩ | ⟨ℓ, β₀, β_b, τ_b_0, τ_b, τ_p, τ_s, rfl⟩
  · exact hvv.2.1
  · exact hvv.2.2.1

/-- EnlargeCyclicSets-Mutable adding `β` to a pair whose cyclic mutable loan is
    covered by `β`: the invariant is preserved and the borrow now stores the
    enlarged set. -/
theorem enlargeWalk_mutStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {β : Lifetime} (hβ : BC.LftLive Γ β) {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α β_b : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty}
    {τ_s : List BC.Ty} {v_c : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s))
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β_b τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hcov : ∃ x ∈ Ω.alphaAt (Env.hctx Γ Ω) π_l,
      BC.LftLe (Env.hctx Γ Ω) (some β) x ∧ ¬ BC.LftDead (Env.hctx Γ Ω) x)
    (hcsk : Env.CyclicSetsLandingKit D := by assumption) :
    ∃ Ω' v'_c, DirectEnlargeCyclicSets Γ Ω Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      EnvRead Ω' π_b (.cyclicMutBorrow ℓ (insert (some β) Α_c) β_b τ_p_0 τ_p τ_c_0 τ_c v'_c) ∧
      v_c.eraseCyclicSets = v'_c.eraseCyclicSets := by
  have hvalid := insert_live (BC.LftLive.hctx hβ)
    (hinv.cyclicSet_live hl (.inl ⟨_, _, _, _, _, rfl⟩))
  have hsub : Α_c ⊆ insert (some β) Α_c := Finset.subset_insert _ _
  obtain ⟨Ω₁, hwb⟩ := hb.write_exists
    (new := .cyclicMutBorrow ℓ (insert (some β) Α_c) β_b τ_p_0 τ_p τ_c_0 τ_c v_c)
  have hl₁ := hwb.enlargeMut_loan_read hb hl
  obtain ⟨Ω', hwl⟩ := hl₁.write_exists
    (new := .cyclicMutLoan vis ℓ (insert (some β) Α_c) α τ_f τ_s)
  obtain ⟨hinv', -⟩ := DirectEnlargeCyclicSets.mutable_preserves_simInvariantW
    hb hl hsub hvalid hwb hwl hinv (insert_cover hcov)
  have hd := DirectEnlargeCyclicSets.mutable hb hl hsub
    hvalid hwb hwl
  obtain ⟨x, hx, hxe⟩ := hb.cyclicSetsEq hd.cyclicSetsEq
  obtain ⟨Α₂, u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets hxe.symm
  have hA := hinv'.wellFormedAndLive.toWellFormed.cyclicSetsAgree.1 hwl.read_written hx
  subst hA
  simp only [Value.eraseCyclicSets, Value.cyclicMutBorrow.injEq] at hxe
  exact ⟨Ω', u, hd, hinv', hx, hxe.2.2.2.2.2.2.2⟩

/-- EnlargeCyclicSets-Reserved adding `β` to a pair whose cyclic reserved borrow
    is covered by `β` under `filterLe β₀`: the invariant is preserved and the
    loan now stores the enlarged set. -/
theorem enlargeWalk_resStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {β : Lifetime} (hβ : BC.LftLive Γ β) {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ βl : Lifetime} {β_b : Option Lifetime}
    {τ_f τ_b_0 τ_b τ_p : BC.Ty} {τ_s τ'_s : List BC.Ty} {v_c : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ βl τ_f τ_s v_c))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s))
    (hcov : ∃ x ∈ BC.LftSet.filterLe (Env.hctx Γ Ω) (some β₀)
        (Ω.alphaAt (Env.hctx Γ Ω) π_b),
      BC.LftLe (Env.hctx Γ Ω) (some β) x ∧ ¬ BC.LftDead (Env.hctx Γ Ω) x)
    (hcsk : Env.CyclicSetsLandingKit D := by assumption) :
    ∃ Ω' v'_c, DirectEnlargeCyclicSets Γ Ω Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      EnvRead Ω' π_l (.cyclicResLoan vis ℓ (insert (some β) Α_c) β₀ βl τ_f τ_s v'_c) ∧
      v_c.eraseCyclicSets = v'_c.eraseCyclicSets := by
  have hvalid := insert_live (BC.LftLive.hctx hβ)
    (hinv.cyclicSet_live hb (.inr ⟨_, _, _, _, _, _, _, rfl⟩))
  have hsub : Α_c ⊆ insert (some β) Α_c := Finset.subset_insert _ _
  obtain ⟨Ω₁, hwl⟩ := hl.write_exists
    (new := .cyclicResLoan vis ℓ (insert (some β) Α_c) β₀ βl τ_f τ_s v_c)
  have hb₁ := hwl.enlargeRes_borrow_read hl hb
  obtain ⟨Ω', hwb⟩ := hb₁.write_exists
    (new := .cyclicResBorrow ℓ (insert (some β) Α_c) β₀ β_b τ_b_0 τ_b τ_p τ'_s)
  obtain ⟨hinv', -⟩ := DirectEnlargeCyclicSets.reserved_preserves_simInvariantW
    hl hb hsub hvalid hwl hwb hinv (insert_cover hcov)
  have hd := DirectEnlargeCyclicSets.reserved hl hb hsub
    hvalid hwl hwb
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
theorem PlaceEval.enlargeWalk {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γp : LftCtx} {Ω : Env}
    {β : Lifetime} (hβ : BC.LftLive Γ β) (hΓp : Γp = Env.hctx Γ Ω) {π π' : Path}
    {v w : Value} {P : Projs}
    {k : Capa} (h : PlaceEval Γp Ω π v P k w π') (hk : k = .deref β)
    (hcsk : Env.CyclicSetsLandingKit D := by assumption) :
    ∀ {Ω_i : Env} {v₁ : Value}, Env.CyclicSetsEq Ω Ω_i →
      Env.SimInvariant D Δ Γ [] Ω_i → v.eraseCyclicSets = v₁.eraseCyclicSets →
      HiddenWrapSite Γp Ω_i β π v₁ →
      ∃ Ω_f w₁, EnlargeCyclicSets Γ Ω_i Ω_f ∧ Env.SimInvariant D Δ Γ [] Ω_f ∧
        Env.CyclicSetsEq Ω Ω_f ∧ HiddenWrapSite Γp Ω_f β π' w₁ ∧
        w.eraseCyclicSets = w₁.eraseCyclicSets := by
  have hβp : BC.LftLive Γp β := hΓp ▸ BC.LftLive.hctx hβ
  have hΓi : ∀ {Ω_i : Env}, Env.CyclicSetsEq Ω Ω_i → Env.hctx Γ Ω_i = Γp :=
    fun hΩ => by rw [hΩ.hctx Γ, hΓp]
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
        simpa [Value.alphaAt] using hiddenWrap_mem_filterLe hβp hle h))
  | @derefPinnedMutBorrow π₀ π₁ v₀ v_c v₂ ℓ α₀ β_c τ_p_0 τ_p τ_c P₀ Q k₀ hsrc hP hallow _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      subst hP
      subst hk
      have hle : BC.LftLe Γp (some β) (some α₀) := by
        rcases hallow with h | ⟨γ, h, hγ⟩
        · cases h
        · cases h
          exact hγ
      obtain ⟨u, rfl, hu⟩ := Value.eq_pinnedMutBorrow_of_eraseCyclicSets he.symm
      exact ih rfl hΩ hinv hu.symm (hs.step (.pinnedMutBorrow .base) (fun _ h => by
        simpa [Value.alphaAt] using hiddenWrap_mem_filterLe hβp hle h))
  | @derefShrBorrow π₀ πl π₂ v₀ vl v₂ ℓ α₀ τ₀ α βl τ vis P' k₀ hsrc hsl hk' _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      subst hk
      have hle : BC.LftLe Γp (some β) (some α₀) := by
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
        hwf.sharedBorrowLinked_hctx_of_envRead hs.envRead (Read.base rfl rfl)
      have hπ := hwf.toWellFormed.slUnique hx hsl'
      rw [hπ] at hsl'
      have hdet := EnvRead.det hx hsl'
      injection hdet with hvis hℓ hβl hvl
      subst hβl
      rw [hΓi hΩ] at hα₀l
      have hsite := hiddenWrapSite_enterLoan_read hwf
        (by rw [hΓi hΩ]; exact hβp) hx
        (by rw [hΓi hΩ]; exact BC.LftLe.trans hle hα₀l)
      rw [hΓi hΩ] at hsite
      exact ih rfl hΩ hinv hu.symm hsite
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
      obtain ⟨Ω₁, u₁, hd, hinv₁, hb₁, hu₁⟩ :=
        enlargeWalk_mutStep hβ hinv hs.envRead hx (by rw [hΓi hΩ]; exact hs.alphaAt)
      obtain ⟨Ω_f, w₁, hen, hinv_f, hΩ_f, hs_f, hw⟩ :=
        ih hk (hΩ.trans hd.cyclicSetsEq) hinv₁ (hxe.2.2.2.2.2.2.2.trans hu₁)
          (hiddenWrapSite_cyclicMutBorrow hb₁ (insert_site hβp))
      exact ⟨Ω_f, w₁, (EnlargeCyclicSets.single hd).trans hen, hinv_f, hΩ_f, hs_f, hw⟩
  | enterVirtualBottom hsrc _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      obtain ⟨u, rfl, hu⟩ := Value.eq_bot_of_eraseCyclicSets he.symm
      exact ih hk hΩ hinv hu.symm
        (hs.step (.bot .base) (fun _ h => by simpa [Value.alphaAt] using h))
  | enterDeadMutBorrow hsrc _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      obtain ⟨u, rfl, hu⟩ := Value.eq_deadMutBorrowSome_of_eraseCyclicSets he.symm
      exact ih hk hΩ hinv hu.symm
        (hs.step (.deadMutBorrow .base) (fun _ h => by simpa [Value.alphaAt] using h))
  | enterDeadShrBorrow hsrc _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      obtain ⟨u, rfl, hu⟩ := Value.eq_deadShrBorrowSome_of_eraseCyclicSets he.symm
      exact ih hk hΩ hinv hu.symm
        (hs.step (.deadShrBorrow .base) (fun _ h => by simpa [Value.alphaAt] using h))
  | enterActivatedResBorrow hsrc _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he.symm
      exact ih hk hΩ hinv hu.symm (hs.step (.activatedResBorrow .base) (fun _ h => by
        simpa [Value.alphaAt] using h))
  | @cyclicResBorrow π₀ πl π₂ v₀ v_c₀ v₂ visl ℓ Α_c β₀ βl β_b τ_f τ_b_0 τ_b τ_p τs τs' P₀ Q₀ k₀ hsrc
      hP hk' hcrl _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      subst hP
      subst hk
      have hle : BC.LftLe Γp (some β) (some β₀) := by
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
      obtain ⟨Ω₁, u₁, hd, hinv₁, hl₁, hu₁⟩ :=
        enlargeWalk_resStep hβ hinv hx hs.envRead
          (by rw [hΓi hΩ]; exact hiddenWrap_mem_filterLe hβp hle hs.alphaAt)
      obtain ⟨Ω_f, w₁, hen, hinv_f, hΩ_f, hs_f, hw⟩ :=
        ih rfl (hΩ.trans hd.cyclicSetsEq) hinv₁ (hxe.2.2.2.2.2.2.2.trans hu₁)
          (hiddenWrapSite_cyclicResLoan hl₁ (insert_site hβp))
      exact ⟨Ω_f, w₁, (EnlargeCyclicSets.single hd).trans hen, hinv_f, hΩ_f, hs_f, hw⟩
  | @enterReservedLoan π₀ π₂ v₀ v_c v₂ res vis ℓ α₀ β₀ α βr τ_p τ_f τs P k₀
      hsrc hk' _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      subst hk
      have hle : BC.LftLe Γp (some β) (some α₀) := by
        rcases hk' with h | h | h | ⟨γ, h, hγ⟩
        · cases h
        · cases h
        · cases h
        · cases h
          exact hγ
      obtain ⟨u, rfl, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he.symm
      exact ih rfl hΩ hinv hu.symm (hs.step (.resLoan .base) (fun _ h => by
        simpa [Value.alphaAt] using hiddenWrap_mem_filterLe hβp hle h))
  | enterActivatedResLoan hsrc _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he.symm
      exact ih hk hΩ hinv hu.symm (hs.step (.activatedResLoan .base) (fun _ h => by
        simpa [Value.alphaAt] using h))
  | fieldTuple hsrc hget hP _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      subst hP
      obtain ⟨us, rfl, hus⟩ := Value.eq_tuple_of_eraseCyclicSets he.symm
      obtain ⟨u, hu, hue⟩ := Values.getElem?_eraseCyclicSets' hus hget
      exact ih hk hΩ hinv hue (hs.step (.tuple hu .base) (fun _ h => by
        simpa [Value.alphaAt, hu] using h))
  | fieldAdt hsrc hget hP _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      subst hP
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he.symm
      obtain ⟨u, hu, hue⟩ := Values.getElem?_eraseCyclicSets' hus hget
      exact ih hk hΩ hinv hue (hs.step (.adt hu .base) (fun _ h => by
        simpa [Value.alphaAt, hu] using h))
  | fieldVariants hsrc hget hP _ ih =>
      intro Ω_i v₁ hΩ hinv he hs
      subst hsrc
      subst hP
      obtain ⟨us, rfl, hus⟩ := Value.eq_variants_of_eraseCyclicSets he.symm
      obtain ⟨u, hu, hue⟩ := Values.getElem?_eraseCyclicSets' hus hget
      exact ih hk hΩ hinv hue (hs.step (.variants hu .base) (fun _ h => by
        simpa [Value.alphaAt, hu] using h))

end BorrowCheck.LLBCA

end
