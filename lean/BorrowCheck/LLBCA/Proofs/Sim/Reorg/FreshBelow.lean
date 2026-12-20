module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step
public import BorrowCheck.BC.Proofs.Basic


@[expose] public section

/-!
# Ending a fresh lifetime

`Eval-CallPtr-Body-Return` runs the callee in a context `Γ₀` which extends the
caller's `Γ` with a fresh lifetime `γ` below every live lifetime of `Γ`, and
returns to `Γ` by ending `γ`. This file packages the lifetime-ending pipeline
for that case: there is no BC ending to simulate (the BC image does not mention
`γ`), and the named bindings need not be endable, only free of hard heads or
endable (`Env.EndableOrNoHard`).
-/

namespace BorrowCheck.BC

open scoped Classical

/-- Only `γ` itself (or a dead lifetime) is below the fresh lifetime. -/
theorem LftLe.freshBelow_to_fresh {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live)
    {a b : Option Lifetime} (hle : LftLe (Γ.freshBelow γ) a b) (hb : b = some γ) :
    a = some γ ∨ LftDead (Γ.freshBelow γ) a := by
  induction hle with
  | refl h => exact Or.inl (h.trans hb)
  | assum hc =>
      exfalso
      cases hb
      rcases Finset.mem_union.mp hc with hc | hc
      · exact hγ (Γ.liveValid _ hc).2
      · obtain ⟨l, hl, heq⟩ := Finset.mem_image.mp hc
        injection heq with _ hl'
        subst hl'
        exact hγ hl
  | trans _ _ ih₁ ih₂ =>
      rcases ih₂ hb with hc | hc
      · exact ih₁ hc
      · exact Or.inr (hc.leDead (by assumption))
  | deadLe hd => exact Or.inr hd

/-- The contexts traversed while placing `γ` below every lifetime of `S`. -/
noncomputable def LftCtx.freshBelowOn (Γ : LftCtx) (γ : Lifetime) (S : Finset Lifetime) :
    LftCtx where
  live := insert γ (Γ.live ∪ S)
  frozen := Γ.frozen
  constraints := Γ.constraints ∪ S.image (fun l => (⟨γ, l⟩ : LftConstraint))
  frozenLive := fun _ hα => Finset.mem_insert_of_mem (Finset.mem_union_left _ (Γ.frozenLive hα))
  liveValid := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Γ.liveValid c hc).1),
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (Γ.liveValid c hc).2)⟩
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_union_right _ hl)⟩

theorem LftCtx.freshBelowOn_empty (Γ : LftCtx) (γ : Lifetime) :
    Γ.freshBelowOn γ ∅ = Γ.addLive γ := by
  ext x
  · simp [LftCtx.freshBelowOn, LftCtx.addLive]
  · rfl
  · simp [LftCtx.freshBelowOn, LftCtx.addLive]

theorem LftCtx.freshBelowOn_insert {Γ : LftCtx} {γ l : Lifetime} {S : Finset Lifetime}
    (hl : l ∈ Γ.live) (hS : S ⊆ Γ.live) :
    Γ.freshBelowOn γ (insert l S) =
      (Γ.freshBelowOn γ S).addConstraint ⟨γ, l⟩ (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ hl)) := by
  ext x
  · simp only [LftCtx.freshBelowOn, LftCtx.addConstraint, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inl (h ▸ hl))
      · exact Or.inr (Or.inl (hS h))
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inl (hS h))
  · rfl
  · simp only [LftCtx.freshBelowOn, LftCtx.addConstraint, Finset.mem_insert, Finset.mem_union,
      Finset.image_insert]
    tauto

theorem LftCtx.freshBelowOn_live (Γ : LftCtx) (γ : Lifetime) :
    Γ.freshBelowOn γ Γ.live = Γ.freshBelow γ := by
  ext x
  · simp [LftCtx.freshBelowOn, LftCtx.freshBelow]
  · rfl
  · rfl

theorem LftCtx.killSet_freshBelow {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) :
    (Γ.freshBelow γ).kill {γ} = Γ := by
  have hbelow : ∀ β ∈ Γ.live,
      ¬ LftLe (Γ.freshBelow γ) (some β) (some γ) := by
    intro β hβ hle
    rcases LftLe.freshBelow_to_fresh hγ hle rfl with h | h
    · cases h
      exact hγ hβ
    · cases h with
      | dead he hn =>
          cases he
          exact hn (Finset.mem_insert_of_mem hβ)
      | emptyDead he => cases he
  ext x
  · simp only [LftCtx.kill, LftCtx.freshBelow, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨rfl | hx, hn⟩
      · exact absurd (.refl) hn
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, hbelow x hx⟩
  · simp only [LftCtx.kill, LftCtx.freshBelow, Finset.mem_filter, Finset.mem_singleton,
      exists_eq_left]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hbelow x (Γ.frozenLive hx)⟩⟩
  · simp only [LftCtx.kill, LftCtx.freshBelow, Finset.mem_filter, Finset.mem_union,
      Finset.mem_image, Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨hx | ⟨l, _, rfl⟩, hn⟩
      · exact hx
      · exact absurd (Or.inl (.refl)) hn
    · intro hx
      exact ⟨Or.inl hx, fun h => h.elim (hbelow _ (Γ.liveValid x hx).1)
        (hbelow _ (Γ.liveValid x hx).2)⟩

theorem LftCtx.noOutliveFrozen_freshBelow {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) :
    NoOutliveFrozen (Γ.freshBelow γ) {γ} := by
  intro α hα
  change α ∈ ((Γ.freshBelow γ).kill {γ}).live
  rw [LftCtx.killSet_freshBelow hγ]
  exact Γ.frozenLive hα

/-- BC `End` is the identity on an environment none of whose lifetimes ends. -/
theorem Env.EndLifetimes.refl_of_noLifetime {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hD : D.WellFormed) (hnone : ∀ p ∈ Ω.bindings, p.2.NoLifetimeFor Γ)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) :
    Env.EndLifetimes D Γ Ω Ω := by
  unfold Env.EndLifetimes
  generalize Ω.bindings = ps at hnone hwf
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
      exact .cons ⟨rfl, Ty.EndLifetimes.refl_of_noLifetime hD
        (hnone p List.mem_cons_self) (hwf p List.mem_cons_self)⟩
        (ih (fun q hq => hnone q (List.mem_cons_of_mem _ hq))
          (fun q hq => hwf q (List.mem_cons_of_mem _ hq)))

/-! ### Transfer of BC operand evaluation to `Γ.freshBelow γ` -/



private theorem Tys.allValid_get {Γ : LftCtx} :
    ∀ {τs : List Ty} {i : Nat} {τ : Ty}, Tys.ValidLifetimes Γ τs →
      τs[i]? = some τ → τ.ValidLifetimes Γ := by
  intro τs i τ h hi
  exact Tys.allValid_iff.mp h τ (List.mem_of_getElem? hi)

private theorem Tys.allValid_set {Γ : LftCtx} {τ : Ty}
    (hτ : τ.ValidLifetimes Γ) {τs : List Ty} {i : Nat}
    (h : Tys.ValidLifetimes Γ τs) :
    Tys.ValidLifetimes Γ (τs.set i τ) := by
  rw [Tys.allValid_iff] at h ⊢
  intro σ hσ
  rcases List.mem_or_eq_of_mem_set hσ with hσ | rfl
  · exact h σ hσ
  · exact hτ

theorem Ty.Write.allValid {Γ : LftCtx} :
    ∀ {τ : Ty} {P : PathElems} {τ_n out : Ty}, Ty.Write τ P τ_n out →
      τ_n.ValidLifetimes Γ → τ.ValidLifetimes Γ → out.ValidLifetimes Γ := by
  intro τ P τ_n out h
  induction h with
  | empty _ hout => intro hn _; subst hout; exact hn
  | derefBox hv _ hout _ ih =>
      intro hn hτ
      subst hv hout
      rw [Ty.ValidLifetimes_box] at hτ ⊢
      exact ih hn hτ
  | mutBorrow hv _ hout _ ih =>
      intro hn hτ
      subst hv hout
      rw [Ty.ValidLifetimes_mutBorrow] at hτ ⊢
      exact ⟨hτ.1, hτ.2.1, ih hn hτ.2.2⟩
  | mutLoan hv _ hout _ ih =>
      intro hn hτ
      subst hv hout
      rw [Ty.ValidLifetimes_mutLoan] at hτ ⊢
      exact ⟨hτ.1, ih hn hτ.2⟩
  | shrBorrow hv _ hout _ ih =>
      intro hn hτ
      subst hv hout
      rw [Ty.ValidLifetimes_shrBorrow] at hτ ⊢
      exact ⟨hτ.1, ih hn hτ.2⟩
  | shrLoan hv _ hout _ ih =>
      intro hn hτ
      subst hv hout
      rw [Ty.ValidLifetimes_shrLoan] at hτ ⊢
      exact ⟨hτ.1, ih hn hτ.2⟩
  | resLoan hv _ hout _ ih =>
      intro hn hτ
      subst hv hout
      rw [Ty.ValidLifetimes_resLoan] at hτ ⊢
      exact ⟨hτ.1, hτ.2.1, hτ.2.2.1, ih hn hτ.2.2.2.1, hτ.2.2.2.2⟩
  | fieldTuple hv hget _ hout _ ih =>
      intro hn hτ
      subst hv hout
      rw [Ty.ValidLifetimes_tuple] at hτ ⊢
      exact Tys.allValid_set (ih hn (Tys.allValid_get hτ hget)) hτ
  | fieldCons hv hget _ hout _ ih =>
      intro hn hτ
      subst hv hout
      rw [Ty.ValidLifetimes_cons] at hτ ⊢
      exact Tys.allValid_set (ih hn (Tys.allValid_get hτ hget)) hτ

private theorem Env.allValid_lookup {Γ : LftCtx} {Ω : Env} {i : Nat} {τ : Ty}
    (hΩ : Env.ValidLifetimes Γ Ω) (hl : Ω.lookup i = some τ) : τ.ValidLifetimes Γ := by
  obtain ⟨⟨x, τ'⟩, hget, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact hΩ x τ' (List.mem_of_getElem? hget)

theorem Env.Write.allValid {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {τ_n : Ty}
    (h : Env.Write Ω π τ_n Ω') (hΩ : Env.ValidLifetimes Γ Ω)
    (hn : τ_n.ValidLifetimes Γ) : Env.ValidLifetimes Γ Ω' := by
  obtain ⟨hπ, rfl, hl, hw⟩ := h
  subst hπ
  have hτ' := Ty.Write.allValid hw hn (Env.allValid_lookup hΩ hl)
  intro x τ₀ hq
  unfold Env.update at hq
  split at hq
  · rcases List.mem_or_eq_of_mem_set hq with hq | hq
    · exact hΩ x τ₀ hq
    · cases hq
      exact hτ'
  · exact hΩ x τ₀ hq

private theorem LftDead.eq_none_of_valid {Γ : LftCtx} {α : Option Lifetime}
    (hd : LftDead Γ α) (hv : LftValid Γ α) : α = none := by
  cases hd with
  | dead h hn =>
      subst h
      exact absurd (LftValid_some.mp hv) hn
  | emptyDead h => exact h

private theorem LftLiveOpt.freshBelow {Γ : LftCtx} {γ : Lifetime} :
    ∀ {α : Option Lifetime}, LftLiveOpt Γ α → LftLiveOpt (Γ.freshBelow γ) α
  | none, h => h.elim
  | some _, h => Finset.mem_insert_of_mem h

theorem Ty.PlaceProj.freshBelow {Γ : LftCtx} {γ : Lifetime} :
    ∀ {τ : Ty} {ps : List Proj} {k : Capa} {τ' : Ty} {ps' : PathElems},
      Ty.PlaceProj Γ τ ps k τ' ps' → (k = .mut ∨ k = .immut) → τ.ValidLifetimes Γ →
        Ty.PlaceProj (Γ.freshBelow γ) τ ps k τ' ps' := by
  intro τ ps k τ' ps' h
  induction h with
  | base h₁ h₂ h₃ => intro _ _; exact .baseOld h₁ h₂ h₃
  | derefBox hv h₁ h₂ _ ih =>
      intro hk hτ
      subst hv
      rw [Ty.ValidLifetimes_box] at hτ
      exact .derefBox rfl h₁ h₂ (ih hk hτ)
  | derefMutBorrow hv h₁ h₂ _ _ ih =>
      intro hk hτ
      subst hv
      rw [Ty.ValidLifetimes_mutBorrow] at hτ
      refine .derefMutBorrowOld rfl h₁ h₂ ?_ (ih hk hτ.2.2)
      rcases hk with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  | derefShrBorrow hv h₁ h₂ hcap _ ih =>
      intro hk hτ
      subst hv
      rw [Ty.ValidLifetimes_shrBorrow] at hτ
      refine .derefShrBorrowOld rfl h₁ h₂ ?_ (ih hk hτ.2)
      rcases hk with rfl | rfl
      · rcases hcap with h | ⟨β, h, -⟩
        · cases h
        · cases h
      · exact Or.inl rfl
  | enterMutLoan hv hdead h₁ h₂ _ ih =>
      intro hk hτ
      subst hv
      rw [Ty.ValidLifetimes_mutLoan] at hτ
      rw [LftVar.monadLift_eq_ofOpt, LftValidV_ofOpt] at hτ
      have hnone := LftDead.eq_none_of_valid hdead hτ.1
      subst hnone
      exact .enterMutLoanOld rfl (.emptyDead rfl) h₁ h₂ (ih hk hτ.2)
  | enterShrLoan hv hne h₁ h₂ _ ih =>
      intro hk hτ
      subst hv
      rw [Ty.ValidLifetimes_shrLoan] at hτ
      exact .enterShrLoanOld rfl hne h₁ h₂ (ih hk hτ.2)
  | enterResLoan hv hlive _ h₁ h₂ _ ih =>
      intro hk hτ
      subst hv
      rw [Ty.ValidLifetimes_resLoan] at hτ
      refine .enterResLoanOld rfl hlive.freshBelow ?_ h₁ h₂ (ih hk hτ.2.2.2.1)
      rcases hk with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  | fieldTuple hv hget h₁ h₂ _ ih =>
      intro hk hτ
      subst hv
      rw [Ty.ValidLifetimes_tuple] at hτ
      exact .fieldTupleOld rfl hget h₁ h₂ (ih hk (Tys.allValid_get hτ hget))
  | fieldCons hv hget h₁ h₂ _ ih =>
      intro hk hτ
      subst hv
      rw [Ty.ValidLifetimes_cons] at hτ
      exact .fieldConsOld rfl hget h₁ h₂ (ih hk (Tys.allValid_get hτ hget))

theorem Env.PlaceProj.freshBelow {Γ : LftCtx} {γ : Lifetime} {Ω : Env} {p : Place} {k : Capa}
    {τ' : Ty} {π : Path} (hk : k = .mut ∨ k = .immut) (h : Env.PlaceProj Γ Ω p k τ' π)
    (hΩ : Env.ValidLifetimes Γ Ω) : Env.PlaceProj (Γ.freshBelow γ) Ω p k τ' π := by
  obtain ⟨hp, hπ, hf, hl, ha⟩ := h
  exact .base hp hπ hf hl (Ty.PlaceProj.freshBelow ha hk (Env.allValid_lookup hΩ hl))

theorem EvalOp.freshBelow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {γ : Lifetime} :
    ∀ {Ω : Env} {op : Operand} {τ : Ty} {Ω' : Env},
      EvalOp D Δ Γ Ω op τ Ω' → Env.ValidLifetimes Γ Ω →
        EvalOp D Δ (Γ.freshBelow γ) Ω op τ Ω' ∧ Env.ValidLifetimes Γ Ω' := by
  intro Ω op τ Ω' h
  induction h with
  | move hop hacc hm hw =>
      intro hΩ
      exact ⟨.move hop (Env.PlaceProj.freshBelow (Or.inl rfl) hacc hΩ) hm hw,
        hw.allValid hΩ (Ty.ValidLifetimes_bot.mpr trivial)⟩
  | copy hop hacc hc =>
      intro hΩ
      exact ⟨.copy hop (Env.PlaceProj.freshBelow (Or.inr rfl) hacc hΩ) hc, hΩ⟩
  | literal hop hτ =>
      intro hΩ
      exact ⟨.literal hop hτ, hΩ⟩
  | literalValue hop hτ =>
      intro hΩ
      exact ⟨.literalValue hop hτ, hΩ⟩
  | tuple hop hτ hops htypes henvs h0 hlast _ ih =>
      intro hΩ
      rename_i Ωs _
      have hvalid : ∀ i (hi : i < Ωs.length), Env.ValidLifetimes Γ Ωs[i] := by
        intro i
        induction i with
        | zero => intro _; simpa [h0] using hΩ
        | succ i ihi =>
            intro hi
            exact (ih i (by omega) (ihi (by omega))).2
      refine ⟨.tuple hop hτ hops htypes henvs h0 hlast
        (fun i hi => (ih i hi (hvalid i (by omega))).1), ?_⟩
      rw [← hlast]
      exact hvalid _ (by omega)
  | cons hop hτ hdecl hn hlτ hwτ hm hops hυs henvs h0 hlast _ hσ hcompat ih =>
      intro hΩ
      rename_i Ωs T_d σ hsteps
      have hvalid : ∀ i (hi : i < Ωs.length), Env.ValidLifetimes Γ Ωs[i] := by
        intro i
        induction i with
        | zero => intro _; simpa [h0] using hΩ
        | succ i ihi =>
            intro hi
            exact (ih i (by omega) (ihi (by omega))).2
      refine ⟨.cons hop hτ hdecl hn hlτ hwτ hm hops hυs henvs h0 hlast
        (fun i hi => (ih i hi (hvalid i (by omega))).1) hσ hcompat, ?_⟩
      rw [← hlast]
      exact hvalid _ (by omega)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- **The reorganization before `Eval-CallPtr`**: introduce a fresh lifetime `γ`
    and place it below every live lifetime. The environment is unchanged. -/
theorem reorganization_freshBelow_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γ : Lifetime} {Ω : Env} (hfresh : Γ.fresh γ) (hγX : γ ∉ Ω.hidden)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Reorg D Δ Γ Ω (Γ.freshBelow γ) Ω ∧ Env.SimInvariant D Δ (Γ.freshBelow γ) [] Ω := by
  have hγ_nlive : γ ∉ Γ.live := hfresh.1
  have hup_orig : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have hup_ne : ∀ c ∈ Ω.upConstraints, c.longer ≠ γ := fun c hc he =>
    hγ_nlive (he ▸ (hup_orig.1 c hc).2)
  have hstep : ∀ S : Finset Lifetime, S ⊆ Γ.live →
      Reorg D Δ Γ Ω (Γ.freshBelowOn γ S) Ω ∧
        Env.SimInvariant D Δ (Γ.freshBelowOn γ S) [] Ω := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        rw [BC.LftCtx.freshBelowOn_empty]
        exact ⟨Reorg.single (DirectReorg.freshLifetime hfresh rfl rfl),
          Env.SimInvariant.addLive hfresh hγX hup_ne hinv⟩
    | insert l S _ ih =>
        intro hsub
        have hl : l ∈ Γ.live := hsub (Finset.mem_insert_self _ _)
        have hS : S ⊆ Γ.live := fun x hx => hsub (Finset.mem_insert_of_mem hx)
        obtain ⟨hr, hi⟩ := ih hS
        rw [BC.LftCtx.freshBelowOn_insert hl hS]
        have hγ : BC.LftLive (Γ.freshBelowOn γ S) γ := Finset.mem_insert_self _ _
        have hl' : BC.LftLive (Γ.freshBelowOn γ S) l :=
          Finset.mem_insert_of_mem (Finset.mem_union_left _ hl)
        have hguard : ∀ c ∈ Ω.upConstraints,
            ¬ BC.LftLe (Γ.freshBelowOn γ S) (some c.longer) (some γ) := by
          intro c hc hle
          have hsubC : (Γ.freshBelowOn γ S).constraints ⊆ (Γ.freshBelow γ).constraints := by
            intro d hd
            rcases Finset.mem_union.mp hd with hΓ | hI
            · exact Finset.mem_union_left _ hΓ
            · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hI
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hS hx))
          have hcl_live : c.longer ∈ (Γ.freshBelowOn γ S).live :=
            Finset.mem_insert_of_mem (Finset.mem_union_left _ (hup_orig.1 c hc).2)
          have hle_fb : BC.LftLe (Γ.freshBelow γ) (some c.longer) (some γ) :=
            BC.LftLe.of_constraints_live hsubC hle c.longer rfl hcl_live
          rcases BC.LftLe.freshBelow_to_fresh hγ_nlive hle_fb rfl with he | hd
          · exact hup_ne c hc (Option.some.inj he)
          · exact BC.LftDead.not_live hd (Finset.mem_insert_of_mem (hup_orig.1 c hc).2)
        exact ⟨hr.trans (Reorg.single (DirectReorg.addConstraint hγ hl' rfl rfl)),
          hi.addConstraint hγ hl' (.inl hguard)⟩
  have h := hstep Γ.live (subset_refl _)
  rwa [BC.LftCtx.freshBelowOn_live] at h

/-- **Ending the fresh lifetime of `Eval-CallPtr-Body-Return`.** The BC image
    does not mention `γ`, so it is its own end point, and the named bindings
    satisfy the relaxed endability of the pipeline. R1′ under a non-endable root (`hR1'`,
    `Env.VisibleHiddenProtIfHard`) is the G-19 carry of `reports/bc3-assess-g19.md` §3, and `hdying`
    (`Env.DyingLoansIfHard`) is `reports/bc3-inv-g19.md` §3.2. Since round 27 it routes through the
    Call-path End lemma `Call.reorganization_endLifetimes_frameTransport_of`. -/
theorem reorganization_endFresh_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γ : Lifetime} {Ω : Env}
    (hγ : γ ∉ Γ.live)
    (hinv : Env.SimInvariant D Δ (Γ.freshBelow γ) [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live)
    (hendable : Env.EndableOrNoHard D Δ Γ (Env.hctx Γ Ω) Ω)
    (hnone : ∀ p ∈ Ω.toBC.bindings, p.2.NoLifetimeFor Γ)
    (hR1' : Env.VisibleHiddenProtIfHard D Δ Γ Ω) (hdying : Env.DyingLoansIfHard D Δ Γ Ω)
    (hca : Env.CurAnchIfHard_m201I D Δ Γ Ω)
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ (Γ.freshBelow γ) {γ} Ω)
    (hPin : ReorgEnd.PinIfHard_m447A D Δ (Γ.freshBelow γ) {γ} Ω) :
    ∃ Ω', Reorg D Δ (Γ.freshBelow γ) Ω Γ Ω' ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC := by
  have hk := BC.LftCtx.killSet_freshBelow hγ
  have hwfBC : ∀ p ∈ Ω.toBC.bindings, p.2.WellFormed D Δ.toBC := by
    intro p hp
    obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hp
    have hmem := Env.mem_bindings_of_mem_curFrame hm
    have hv := ((hinv.core.wellFormedAndLive.bindingsWf (b, v) hmem).weak hinv.core.wellFormedAndLive.declsWf).toBCWF
    cases b with
    | anon => simp at he
    | named x =>
        simp only [Option.some.injEq] at he
        exact he ▸ hv
  have hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (Γ.freshBelow γ) := by
    have h := hinv.varFrozen
    simp only [Env.consAnonList_nil] at h
    exact h
  obtain ⟨Ω', hreorg, hinv', hto, -, -, -, -, -, -, -, -, -⟩ :=
    Call.reorganization_endLifetimes_frameTransport_of (Γ₀ := Γ.freshBelow γ)
      (Φ := fun _ => (Γ.freshBelow γ).frozen) subset_rfl hinv
      (BC.LftCtx.noOutliveFrozen_freshBelow hγ) (by rw [hk]; exact hup_live)
      (by rw [hk]; exact hendable)
      (BC.Env.EndLifetimes.refl_of_noLifetime hinv.core.wellFormedAndLive.declsWf (by rw [hk]; exact hnone)
        hwfBC) hvars (by rw [hk]; exact hR1') (by rw [hk]; exact hdying) (by rw [hk]; exact hca)
      hG19 hPin
  have hctx : (Γ.freshBelow γ).endLifetimes {γ} = Γ := hk
  rw [hctx] at hreorg hinv'
  exact ⟨Ω', hreorg, hinv', hto⟩

end BorrowCheck.LLBCA

end
