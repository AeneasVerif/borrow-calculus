/-
  BorrowCheck.LLBCA.Proofs.Sim.Call.Source.CalleeSubtypeExists — BC Reorg-Subtype-Exists in a
  callee body, instantiated into the caller (`callee_reorg_subtypeExists`).

  The bindable lifetimes `Α ∪ Β` are off-signature, so the instantiation `σ` maps them
  injectively to fresh lifetimes; the instance in `liftContext Γ Ξ σ` uses `σ(Α)`, `σ(Β)`,
  `σ(C)`. The extended environment subtyping is transported by `ExtEnvSubtype.instSubst`, along a
  finitely supported map agreeing with `σ` on the lifetimes involved (`LftMorph` requires all but
  finitely many lifetimes to be fixed). Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.ExtTypeSubstRec
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodySubst
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyEnvironment

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open Classical

/-- **A finitely supported map agreeing with `σ` on `R`**, sending the other lifetimes outside
    `T` (which contains `σ(R)`). -/
theorem exists_cofinite_agree (σ : Lifetime → Lifetime) (R T : Finset Lifetime)
    (hRT : ∀ x ∈ R, σ x ∈ T) :
    ∃ σ' : Lifetime → Lifetime, (∀ x ∈ R, σ' x = σ x) ∧ (∀ x, x ∉ R → σ' x ∉ T) ∧
      ∃ S : Finset Lifetime, ∀ y, y ∉ S → σ' y = y ∧ ∀ a, σ' a = y → a = y := by
  set U := T \ R with hU
  have hxs : BC.Fresh U.toList.length U.toList ∅ := ⟨rfl, Finset.nodup_toList U, by simp⟩
  obtain ⟨ys, hylen, hynd, hys⟩ := BC.Lifetime.exists_fresh_list (T ∪ R) U.toList.length
  obtain ⟨ρ, hρ, -, -⟩ := hxs.exists_perm_supp (βs' := ys) ⟨hylen, hynd, by simp⟩
  let σ' : Lifetime → Lifetime := fun x => if x ∈ R then σ x else if x ∈ U then ρ x else x
  have hU_ys : ∀ x ∈ U, ρ x ∈ ys := fun x hx => by
    rw [← hρ]
    exact List.mem_map_of_mem (Finset.mem_toList.mpr hx)
  have hysT : ∀ y ∈ ys, y ∉ T ∪ R := hys
  refine ⟨σ', fun x hx => by simp only [σ', hx, if_true], fun x hx => ?_,
    T ∪ R ∪ ys.toFinset, fun y hy => ?_⟩
  · by_cases hxU : x ∈ U
    · simp only [σ', hx, hxU, if_true, if_false]
      exact fun h => hysT _ (hU_ys x hxU) (Finset.mem_union_left _ h)
    · simp only [σ', hx, hxU, if_false]
      intro hxT
      exact hxU (Finset.mem_sdiff.mpr ⟨hxT, hx⟩)
  · simp only [Finset.mem_union, List.mem_toFinset, not_or] at hy
    obtain ⟨⟨hyT, hyR⟩, hyys⟩ := hy
    have hyU : y ∉ U := fun h => hyT (Finset.mem_sdiff.mp h).1
    refine ⟨by simp only [σ', hyR, hyU, if_false], fun a ha => ?_⟩
    by_cases haR : a ∈ R
    · simp only [σ', haR, if_true] at ha
      exact absurd (ha ▸ hRT a haR) hyT
    · by_cases haU : a ∈ U
      · simp only [σ', haR, haU, if_true, if_false] at ha
        exact absurd (ha ▸ hU_ys a haU) hyys
      · simpa only [σ', haR, haU, if_false] using ha

/-- The lifetimes of a substituted value: images of its lifetimes and lifetimes of the types
    substituted for its type variables. -/
theorem value_mem_allLifetimes_subst {σ : BC.Subst} (hcl : ∀ a, (σ.ty a).ClosedIn [])
    (v : BC.Value) {x : Lifetime} (hx : x ∈ (v.subst σ).allLifetimes) :
    (∃ y ∈ v.allLifetimes, σ.lft y = x) ∨ ∃ a, x ∈ (σ.ty a).allLifetimes := by
  rw [BC.Value.subst_eq_substLifetimes_ty] at hx
  rcases BC.Value.mem_allLifetimes_subst_id hcl _ hx with h | h
  · rw [BC.Value.allLifetimes_substLifetimes] at h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    exact Or.inl ⟨y, hy, rfl⟩
  · exact Or.inr h

theorem lftCtx_mem_lifetimes_of_live {Ξ₀ : BC.LftCtx} {x : Lifetime} (hx : x ∈ Ξ₀.live) :
    x ∈ Ξ₀.lifetimes :=
  Finset.mem_union_left _ (Finset.mem_union_left _ hx)

theorem env_mem_allLifetimes {Ω : BC.Env} {x : Lifetime} :
    x ∈ Ω.allLifetimes ↔ ∃ p ∈ Ω.bindings, x ∈ p.2.allLifetimes := by
  unfold BC.Env.allLifetimes
  rw [mem_foldl_union (fun p : String × BC.Value => p.2.allLifetimes) Ω.bindings ∅ x]
  simp

/-- **BC Reorg-Subtype-Exists in a callee body, instantiated into the caller.** The source
    instance has bindable lifetimes `Α ∪ Β` and constraints `C` (the contexts `Γ₁` and `Γ''` of
    the rule are given by their fields); the target instance in `liftContext Γ Ξ σ` uses their
    images. The forgettable type arguments need those lifetime arguments `α⃗` which occur in
    them live in the caller (a premise of BC Eval-Call). -/
theorem callee_reorg_subtypeExists
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved : Env} {Ω Ω' : BC.Env}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d (.ofBC Γ) αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hαlive : ∀ τ ∈ τs, ∀ x ∈ τ.allLifetimes, x ∈ αs → BC.LftLive Γ x)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hcl : ∀ a, (σ.ty a).ClosedIn [])
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx)
    {Α Β : Finset Lifetime} {C : Finset BC.LftConstraint} {Γ₁ : BC.ExtLftCtx} {Γ'' : BC.LftCtx}
    (hΑlive : Α ⊆ Ξ.live) (hΑfrozen : Α ∩ Ξ.frozen = ∅)
    (hcon : ∀ c ∈ Ξ.constraints, c.shorter ≠ c.longer → c.shorter ∉ Α ∧ c.longer ∉ Α)
    (hΒ : Β ∩ (Ξ.lifetimes ∪ Ω.allLifetimes) = ∅)
    (hC : (↑C : Set BC.LftConstraint) ⊆ {c | ∃ «λ» ∈ Ξ.live \ Α, ∃ β ∈ Β, c = ⟨«λ», β⟩})
    (hΓ₁live : Γ₁.ctx.live = Ξ.live ∪ Β) (hΓ₁cons : Γ₁.ctx.constraints = Ξ.constraints ∪ C)
    (hΓ₁X : Γ₁.exists = Α ∪ Β) (hΓ₁Y : Γ₁.consumed = ∅)
    (hsub : BC.ExtEnvSubtype D f_d.tyVarCtx Γ₁ Ω Ω')
    (hΓ''live : Γ''.live = (Ξ.live \ Α) ∪ Β) (hΓ''frozen : Γ''.frozen = Ξ.frozen)
    (hΓ''cons : Γ''.constraints =
      Ξ.constraints.filter (fun c => c.shorter ∉ Α ∧ c.longer ∉ Α) ∪ C)
    (hvalid : BC.Env.AllValidLifetimes Γ'' Ω') :
    BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ Γ'' σ.applyLft) (substEnv σ Ω') := by
  set σl := σ.applyLft with hσl
  -- the instantiation on off-signature lifetimes
  have hnotcaller : ∀ a, a ∉ f_d.lifetimes → σl a ∉ Γ.live := fun a ha h =>
    (hfresh.2 a ha).1 h
  have hinj : ∀ a, a ∉ f_d.lifetimes → ∀ x, σl x = σl a → x = a := by
    intro a ha x he
    by_cases hx : x ∈ f_d.lifetimes
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hm := List.mem_of_getElem? (hσlft i f_d.lifetimes[i] (List.getElem?_eq_getElem hi))
      rw [he] at hm
      exact absurd hm (hfresh.2 a ha).2.1
    · exact hfresh.1 x a hx ha he
  have hsigfrozen : ∀ x ∈ f_d.lifetimes, x ∈ Ξ.live := fun x hx => Ξ.frozenLive (hsig x hx)
  have hΞlft : ∀ x ∈ Ξ.live, x ∈ Ξ.lifetimes := fun x hx => lftCtx_mem_lifetimes_of_live hx
  have hΑsig : ∀ a ∈ Α, a ∉ f_d.lifetimes := fun a ha hs => by
    have : a ∈ Α ∩ Ξ.frozen := Finset.mem_inter.mpr ⟨ha, hsig a hs⟩
    rw [hΑfrozen] at this
    exact Finset.notMem_empty a this
  have hΒΞ : ∀ b ∈ Β, b ∉ Ξ.lifetimes := fun b hb h => by
    have : b ∈ Β ∩ (Ξ.lifetimes ∪ Ω.allLifetimes) :=
      Finset.mem_inter.mpr ⟨hb, Finset.mem_union_left _ h⟩
    rw [hΒ] at this
    exact Finset.notMem_empty b this
  have hΒΩ : ∀ b ∈ Β, b ∉ Ω.allLifetimes := fun b hb h => by
    have : b ∈ Β ∩ (Ξ.lifetimes ∪ Ω.allLifetimes) :=
      Finset.mem_inter.mpr ⟨hb, Finset.mem_union_right _ h⟩
    rw [hΒ] at this
    exact Finset.notMem_empty b this
  have hΒsig : ∀ b ∈ Β, b ∉ f_d.lifetimes := fun b hb hs => hΒΞ b hb (hΞlft b (hsigfrozen b hs))
  have hXsig : ∀ x ∈ Α ∪ Β, x ∉ f_d.lifetimes := fun x hx => by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hΑsig x hx
    · exact hΒsig x hx
  -- the type arguments
  have htyargs : ∀ a, (∃ τ ∈ τs, σ.ty a = τ) ∨ σ.ty a = .var a := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact Or.inl ⟨_, List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)), rfl⟩
    · exact Or.inr (hfallback a ha)
  have hnotarg : ∀ a, ∀ b, b ∉ f_d.lifetimes → σl b ∉ (σ.ty a).allLifetimes := by
    intro a b hb hm
    rcases htyargs a with ⟨τ, hτ, he⟩ | he
    · rw [he] at hm
      exact (hfresh.2 b hb).2.2.1 τ hτ hm
    · rw [he] at hm
      simp [BC.Value.allLifetimes] at hm
  -- the target data
  set L := liftContext Γ Ξ σl with hL
  set Α' := Α.image σl with hΑ'def
  set Β' := Β.image σl with hΒ'def
  set C' := C.image (BC.LftConstraint.substLifetimes σl) with hC'def
  have hLlive : L.live = Γ.live ∪ Ξ.live.image σl := rfl
  have hLfrozen : L.frozen = Γ.live ∪ Ξ.frozen.image σl := rfl
  have hLcons : L.constraints =
      Γ.constraints ∪ Ξ.constraints.image (BC.LftConstraint.substLifetimes σl) := rfl
  have himgΑ : ∀ x, σl x ∈ Α' → x ∈ Α := fun x hx => by
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hx
    exact hinj a (hΑsig a ha) x he.symm ▸ ha
  have himgΒ : ∀ x, σl x ∈ Β' → x ∈ Β := fun x hx => by
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hx
    exact hinj b (hΒsig b hb) x he.symm ▸ hb
  have hΑ'caller : ∀ y ∈ Α', y ∉ Γ.live := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact hnotcaller a (hΑsig a ha)
  have hΒ'caller : ∀ y ∈ Β', y ∉ Γ.live := fun y hy => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact hnotcaller b (hΒsig b hb)
  have hconsCaller : ∀ c ∈ Γ.constraints, c.shorter ∈ Γ.live ∧ c.longer ∈ Γ.live :=
    fun c hc => Γ.liveValid c hc
  -- the extended environment subtyping
  have hEnv : ∀ Γ₁t : BC.ExtLftCtx, Γ₁t.ctx.live = L.live ∪ Β' → Γ₁t.ctx.frozen = L.frozen →
      Γ₁t.ctx.constraints = L.constraints ∪ C' → Γ₁t.exists = Α' ∪ Β' → Γ₁t.consumed = ∅ →
      BC.ExtEnvSubtype D Δ Γ₁t (substEnv σ Ω) (substEnv σ Ω') := by
    intro Γ₁t htlive htfrozen htcons htX htY
    have htforb : Γ₁t.forbidden = Α' ∪ Β' := by
      simp [BC.ExtLftCtx.forbidden, htX, htY]
    have hforb₁ : Γ₁.forbidden = Α ∪ Β := by
      simp [BC.ExtLftCtx.forbidden, hΓ₁X, hΓ₁Y]
    set R := Γ₁.ctx.lifetimes ∪ Γ₁.exists ∪ Ω.allLifetimes ∪ Ω'.allLifetimes with hR
    set T := Γ₁t.ctx.lifetimes ∪ Γ₁t.forbidden ∪ R.image σl with hT
    obtain ⟨σ', hagree, hout, S, hS⟩ :=
      exists_cofinite_agree σl R T (fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    have hRlft : ∀ x ∈ Γ₁.ctx.lifetimes, x ∈ R := fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    have hRX : ∀ x ∈ Γ₁.exists, x ∈ R := fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have hRΩ : ∀ x ∈ Ω.allLifetimes, x ∈ R := fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    have hRΩ' : ∀ x ∈ Ω'.allLifetimes, x ∈ R := fun x hx => Finset.mem_union_right _ hx
    have hTlive : ∀ y ∈ Γ₁t.ctx.live, y ∈ T := fun y hy =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (lftCtx_mem_lifetimes_of_live hy))
    have hTforb : ∀ y ∈ Γ₁t.forbidden, y ∈ T := fun y hy =>
      Finset.mem_union_left _ (Finset.mem_union_right _ hy)
    have hcl₁ : ∀ k ∈ Γ₁.ctx.constraints, k.shorter ∈ R ∧ k.longer ∈ R := fun k hk =>
      ⟨hRlft _ (lftCtx_mem_lifetimes_of_live (Γ₁.ctx.liveValid k hk).1),
        hRlft _ (lftCtx_mem_lifetimes_of_live (Γ₁.ctx.liveValid k hk).2)⟩
    have hm : BC.LftMorph (Option.map σ') Γ₁.ctx Γ₁t.ctx := by
      refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, ⟨S, fun y hy => ⟨?_, ?_⟩⟩⟩
      · simp only [Option.map_some, hagree _ (hcl₁ k hk).1, hagree _ (hcl₁ k hk).2]
        refine .assum ?_
        rw [htcons]
        rw [hΓ₁cons] at hk
        rcases Finset.mem_union.mp hk with hk | hk
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)
      · simp only [Option.map_some]
        refine .mem fun hl => ?_
        by_cases hxR : x ∈ R
        · rw [hagree x hxR] at hl
          have hxsig : x ∉ f_d.lifetimes := fun hs => hx (by
            rw [BC.LftLive, hΓ₁live]; exact Finset.mem_union_left _ (hsigfrozen x hs))
          rw [htlive, hLlive] at hl
          simp only [hΒ'def, Finset.mem_union, Finset.mem_image] at hl
          rcases hl with (hl | ⟨y, hy, he⟩) | ⟨y, hy, he⟩
          · exact hnotcaller x hxsig hl
          · exact hx (by rw [BC.LftLive, hΓ₁live, ← hinj x hxsig y he]
                         exact Finset.mem_union_left _ hy)
          · exact hx (by rw [BC.LftLive, hΓ₁live, ← hinj x hxsig y he]
                         exact Finset.mem_union_right _ hy)
        · exact hout x hxR (hTlive _ hl)
      · simp only [Option.map_some, (hS y hy).1]
      · intro o ho
        rcases o with _ | a
        · cases ho
        · simp only [Option.map_some, Option.some.injEq] at ho
          rw [(hS y hy).2 a ho]
    have hI : BC.ExtLftCtx.InstOk σ' Γ₁ Γ₁t := by
      refine ⟨hm, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx y hy he => ?_,
        fun y hy => ?_, fun x hx c hc hs => ?_, by rw [htY]; exact Finset.inter_empty _,
        fun x hx => ?_⟩
      · rw [hagree x (hRX x hx), htX]
        rw [hΓ₁X] at hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
      · rw [htY] at hx; exact absurd hx (Finset.notMem_empty _)
      · rw [hforb₁]
        by_cases hxR : x ∈ R
        · rw [hagree x hxR, htX] at hx
          rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union_left _ (himgΑ x hx)
          · exact Finset.mem_union_right _ (himgΒ x hx)
        · exact absurd (hTforb _ (Finset.mem_union_left _ hx)) (hout x hxR)
      · rw [hagree x (hRX x hx), hagree y (by rw [hforb₁] at hy; exact hRX y (hΓ₁X ▸ hy))] at he
        rw [hΓ₁X] at hx
        exact (hinj x (hXsig x hx) y he.symm).symm
      · rw [htX] at hy
        rw [htlive, hLlive]
        rcases Finset.mem_union.mp hy with hy | hy
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (hΑlive ha)))
        · exact Finset.mem_union_right _ hy
      · rw [hagree x (hRX x hx)] at hs ⊢
        rw [hΓ₁X] at hx
        have hxsig := hXsig x hx
        rw [htcons, hLcons] at hc
        rcases Finset.mem_union.mp hc with hc | hc
        · rcases Finset.mem_union.mp hc with hc | hc
          · exact absurd (hs ▸ (hconsCaller c hc).1) (hnotcaller x hxsig)
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
            simp only [BC.LftConstraint.substLifetimes] at hs ⊢
            have hks := hinj x hxsig k.shorter hs
            rcases Finset.mem_union.mp hx with hxΑ | hxΒ
            · by_cases hkk : k.shorter = k.longer
              · rw [← hkk, hs]
              · exact absurd (hks ▸ hxΑ) (hcon k hk hkk).1
            · exact absurd (hks ▸ hΞlft _ (Ξ.liveValid k hk).1) (hΒΞ x hxΒ)
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨«λ», hlam, β, -, rfl⟩ := hC (Finset.mem_coe.mpr hk)
          simp only [BC.LftConstraint.substLifetimes] at hs
          have hlx := hinj x hxsig «λ» hs
          rcases Finset.mem_union.mp hx with hxΑ | hxΒ
          · exact absurd (hlx ▸ hxΑ) (Finset.mem_sdiff.mp hlam).2
          · exact absurd (hlx ▸ hΞlft _ (Finset.mem_sdiff.mp hlam).1) (hΒΞ x hxΒ)
      · rw [hΓ₁X] at hx
        rw [hΓ₁live]
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (hΑlive hx)
        · exact Finset.mem_union_right _ hx
    have hθF : ∀ a, Γ₁t.NoForbidden (σ.ty a) := by
      intro a
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
      rw [htforb] at hy₂
      have hy₁' := BC.Value.lifetimes_subset_allLifetimes _ hy₁
      rcases Finset.mem_union.mp hy₂ with hy₂ | hy₂
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy₂
        exact hnotarg a b (hΑsig b hb) hy₁'
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy₂
        exact hnotarg a b (hΒsig b hb) hy₁'
    have hTF : BC.TyForgetOk D Δ f_d.tyVarCtx σ.ty Γ₁t := by
      refine BC.TyForgetOk.of_caller hD (Γ_c := Γ) (fun c hc => .assum ?_) (fun x hx h => ?_)
        (fun a ha => ⟨callee_type_variable_forgettable (Ξ := Γ) hD hσty hw hl hf
          (fun _ hc => .assum hc) a ha, callee_type_variable_wellFormed hσty hw a ha,
          fun x hx => ⟨?_, ?_⟩⟩)
      · rw [htcons, hLcons]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)
      · rw [htforb] at h
        rcases Finset.mem_union.mp h with h | h
        · exact hΑ'caller x h hx
        · exact hΒ'caller x h hx
      · by_cases hxc : x ∈ Γ.live
        · exact Or.inl hxc
        · refine Or.inr fun hxl => ?_
          rw [htlive, hLlive] at hxl
          simp only [hΒ'def, Finset.mem_union, Finset.mem_image] at hxl
          rcases hxl with (hxl | ⟨y, -, rfl⟩) | ⟨y, hy, rfl⟩
          · exact hxc hxl
          · by_cases hys : y ∈ f_d.lifetimes
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hys
              have hxα := List.mem_of_getElem?
                (hσlft i f_d.lifetimes[i] (List.getElem?_eq_getElem hi))
              rcases htyargs a with ⟨τ, hτ, he⟩ | he
              · rw [he] at hx
                exact hxc (hαlive τ hτ _ hx hxα)
              · rw [he] at hx
                simp [BC.Value.allLifetimes] at hx
            · exact hnotarg a y hys hx
          · exact hnotarg a y (hΒsig y hy) hx
      · intro h
        rw [htforb] at h
        rcases Finset.mem_union.mp h with h | h
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
          exact hnotarg a b (hΑsig b hb) hx
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
          exact hnotarg a b (hΒsig b hb) hx
    have h := BC.ExtEnvSubtype.instSubst (Δ := Δ) hD hI hsub hwΩ σ.ty hcl hθF hTF
    have hconv : ∀ (Ω₀ : BC.Env), (∀ x ∈ Ω₀.allLifetimes, x ∈ R) →
        (⟨Ω₀.bindings.map (fun p => (p.1, (p.2.substLifetimes σ').subst ⟨id, σ.ty⟩))⟩ :
          BC.Env) = substEnv σ Ω₀ := by
      intro Ω₀ hΩ₀
      simp only [substEnv]
      congr 1
      apply List.map_congr_left
      intro p hp
      rw [BC.Value.subst_eq_substLifetimes_ty p.2 σ, BC.Value.substLifetimes_congr p.2
        (fun x hx => hagree x (hΩ₀ x (env_mem_allLifetimes.mpr ⟨p, hp, hx⟩)))]
      rfl
    rw [hconv Ω hRΩ, hconv Ω' hRΩ'] at h
    exact h
  -- the target instance
  have hfields : ∀ Γt : BC.LftCtx, Γt.live = (L.live \ Α') ∪ Β' → Γt.frozen = L.frozen →
      Γt.constraints = L.constraints.filter (fun c => c.shorter ∉ Α' ∧ c.longer ∉ Α') ∪ C' →
      liftContext Γ Γ'' σl = Γt := by
    intro Γt hlive hfrozen hcons
    apply BC.LftCtx.ext
    · rw [hlive]
      show Γ.live ∪ Γ''.live.image σl = _
      rw [hΓ''live]
      ext y
      simp only [hLlive, hΑ'def, hΒ'def, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro (hy | ⟨x, (⟨hx, hxΑ⟩ | hx), rfl⟩)
        · exact Or.inl ⟨Or.inl hy, fun ⟨a, ha, he⟩ => hΑ'caller _ (Finset.mem_image.mpr ⟨a, ha, he⟩) hy⟩
        · refine Or.inl ⟨Or.inr ⟨x, hx, rfl⟩, fun ⟨a, ha, he⟩ => hxΑ ?_⟩
          exact hinj a (hΑsig a ha) x he.symm ▸ ha
        · exact Or.inr ⟨x, hx, rfl⟩
      · rintro (⟨hy | ⟨x, hx, rfl⟩, hn⟩ | ⟨x, hx, rfl⟩)
        · exact Or.inl hy
        · exact Or.inr ⟨x, Or.inl ⟨hx, fun hxΑ => hn ⟨x, hxΑ, rfl⟩⟩, rfl⟩
        · exact Or.inr ⟨x, Or.inr hx, rfl⟩
    · rw [hfrozen]
      show Γ.live ∪ Γ''.frozen.image σl = _
      rw [hΓ''frozen, hLfrozen]
    · rw [hcons]
      show Γ.constraints ∪ Γ''.constraints.image (BC.LftConstraint.substLifetimes σl) = _
      rw [hΓ''cons]
      ext c
      simp only [hLcons, hΑ'def, hC'def, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro (hc | ⟨k, (⟨hk, hks, hkl⟩ | hk), rfl⟩)
        · exact Or.inl ⟨Or.inl hc,
            fun ⟨a, ha, he⟩ => hΑ'caller _ (Finset.mem_image.mpr ⟨a, ha, he⟩) (hconsCaller c hc).1,
            fun ⟨a, ha, he⟩ => hΑ'caller _ (Finset.mem_image.mpr ⟨a, ha, he⟩) (hconsCaller c hc).2⟩
        · refine Or.inl ⟨Or.inr ⟨k, hk, rfl⟩, fun ⟨a, ha, he⟩ => hks ?_,
            fun ⟨a, ha, he⟩ => hkl ?_⟩
          · exact hinj a (hΑsig a ha) _ he.symm ▸ ha
          · exact hinj a (hΑsig a ha) _ he.symm ▸ ha
        · exact Or.inr ⟨k, hk, rfl⟩
      · rintro (⟨hc | ⟨k, hk, rfl⟩, hs, hl⟩ | ⟨k, hk, rfl⟩)
        · exact Or.inl hc
        · exact Or.inr ⟨k, Or.inl ⟨hk, fun hkΑ => hs ⟨_, hkΑ, rfl⟩, fun hkΑ => hl ⟨_, hkΑ, rfl⟩⟩,
            rfl⟩
        · exact Or.inr ⟨k, Or.inr hk, rfl⟩
  have hvalidL : BC.Env.AllValidLifetimes (liftContext Γ Γ'' σl) (substEnv σ Ω') := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact callee_allValid_subst hσty hfallback hcl hl (hvalid q hq)
  refine BC.DirectReorg.subtypeExists (Α := Α') (Β := Β') (C := C') ?_ ?_ ?_ ?_ ?_ rfl
    (hEnv _ rfl rfl rfl rfl rfl) rfl ?_ (hfields _ rfl rfl rfl)
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    rw [hLlive]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hΑlive ha))
  · apply Finset.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy₁
    rw [hLfrozen] at hy₂
    rcases Finset.mem_union.mp hy₂ with h | h
    · exact hΑ'caller _ hy₁ h
    · obtain ⟨f, hf', he⟩ := Finset.mem_image.mp h
      have hfa := hinj a (hΑsig a ha) f he
      have : a ∈ Α ∩ Ξ.frozen := Finset.mem_inter.mpr ⟨ha, hfa ▸ hf'⟩
      rw [hΑfrozen] at this
      exact Finset.notMem_empty a this
  · intro c hc hne
    rw [hLcons] at hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact ⟨fun h => hΑ'caller _ h (hconsCaller c hc).1,
        fun h => hΑ'caller _ h (hconsCaller c hc).2⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
      simp only [BC.LftConstraint.substLifetimes] at hne ⊢
      have hkne : k.shorter ≠ k.longer := fun h => hne (by rw [h])
      exact ⟨fun h => (hcon k hk hkne).1 (himgΑ _ h), fun h => (hcon k hk hkne).2 (himgΑ _ h)⟩
  · apply Finset.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy₁
    have hbsig := hΒsig b hb
    rcases Finset.mem_union.mp hy₂ with h | h
    · have hl' := BC.LftCtx.mem_live_of_mem_lifetimes h
      rw [hLlive] at hl'
      rcases Finset.mem_union.mp hl' with h' | h'
      · exact hnotcaller b hbsig h'
      · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h'
        exact hΒΞ b hb (hinj b hbsig x he ▸ hΞlft x hx)
    · obtain ⟨p, hp, hx⟩ := env_mem_allLifetimes.mp h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      rcases value_mem_allLifetimes_subst hcl q.2 hx with ⟨z, hz, he⟩ | ⟨a, ha⟩
      · have hzb := hinj b hbsig z he
        exact hΒΩ b hb (hzb ▸ env_mem_allLifetimes.mpr ⟨q, hq, hz⟩)
      · exact hnotarg a b hbsig ha
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    obtain ⟨«λ», hlam, β, hβ, rfl⟩ := hC (Finset.mem_coe.mpr hk)
    refine ⟨σl «λ», Finset.mem_sdiff.mpr ⟨?_, fun h => (Finset.mem_sdiff.mp hlam).2 (himgΑ _ h)⟩,
      σl β, Finset.mem_image_of_mem _ hβ, rfl⟩
    rw [hLlive]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hlam).1)
  · refine (?_ : ∀ Γt : BC.LftCtx, liftContext Γ Γ'' σl = Γt →
      BC.Env.AllValidLifetimes Γt (substEnv σ Ω')) _ (hfields _ rfl rfl rfl)
    intro Γt h
    rw [← h]
    exact hvalidL

end BorrowCheck.LLBCA.Call

end
