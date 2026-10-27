module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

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
    (Γ.freshBelow γ).killSet {γ} = Γ := by
  have hbelow : ∀ β ∈ Γ.live,
      ¬ LftLe (Γ.freshBelow γ) (some β) (some γ) := by
    intro β hβ hle
    rcases LftLe.freshBelow_to_fresh hγ hle rfl with h | h
    · cases h
      exact hγ hβ
    · cases h with
      | mem hn => exact hn (Finset.mem_insert_of_mem hβ)
  ext x
  · simp only [LftCtx.killSet, LftCtx.freshBelow, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨rfl | hx, hn⟩
      · exact absurd (.refl rfl) hn
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, hbelow x hx⟩
  · simp only [LftCtx.killSet, LftCtx.freshBelow, Finset.mem_filter, Finset.mem_singleton,
      exists_eq_left]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hbelow x (Γ.frozenLive hx)⟩⟩
  · simp only [LftCtx.killSet, LftCtx.freshBelow, Finset.mem_filter, Finset.mem_union,
      Finset.mem_image, Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨hx | ⟨l, _, rfl⟩, hn⟩
      · exact hx
      · exact absurd (Or.inl (.refl rfl)) hn
    · intro hx
      exact ⟨Or.inl hx, fun h => h.elim (hbelow _ (Γ.liveValid x hx).1)
        (hbelow _ (Γ.liveValid x hx).2)⟩

theorem LftCtx.endableLifetimeCtx_freshBelow {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) :
    EndableLifetimeCtx (Γ.freshBelow γ) {γ} := by
  rintro ⟨α, hα, hdead⟩
  have hα' : α ∈ ((Γ.freshBelow γ).killSet {γ}).live := by
    rw [LftCtx.killSet_freshBelow hγ]
    exact Γ.frozenLive hα
  cases hdead with
  | mem hn => exact hn hα'

/-- BC `End` is the identity on an environment none of whose lifetimes ends. -/
theorem Env.EndLifetimes.refl_of_noLifetime {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hD : D.WellFormed) (hnone : ∀ p ∈ Ω.bindings, p.2.noLifetimeFor Γ)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) :
    Env.EndLifetimes D Γ Ω Ω := by
  unfold Env.EndLifetimes
  generalize Ω.bindings = ps at hnone hwf
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
      exact .cons ⟨rfl, Value.EndLifetimes.refl_of_noLifetime hD
        (hnone p List.mem_cons_self) (hwf p List.mem_cons_self)⟩
        (ih (fun q hq => hnone q (List.mem_cons_of_mem _ hq))
          (fun q hq => hwf q (List.mem_cons_of_mem _ hq)))

/-! ### Transfer of BC operand evaluation to `Γ.freshBelow γ` -/



private theorem Values.allValid_get {Γ : LftCtx} :
    ∀ {τs : List Value} {i : Nat} {τ : Value}, Values.AllValidLifetimes Γ τs →
      τs[i]? = some τ → τ.AllValidLifetimes Γ := by
  intro τs i τ h hi
  exact Values.allValid_iff.mp h τ (List.mem_of_getElem? hi)

private theorem Values.allValid_set {Γ : LftCtx} {τ : Value}
    (hτ : τ.AllValidLifetimes Γ) {τs : List Value} {i : Nat}
    (h : Values.AllValidLifetimes Γ τs) :
    Values.AllValidLifetimes Γ (τs.set i τ) := by
  rw [Values.allValid_iff] at h ⊢
  intro σ hσ
  rcases List.mem_or_eq_of_mem_set hσ with hσ | rfl
  · exact h σ hσ
  · exact hτ

theorem Write.allValid {Γ : LftCtx} :
    ∀ {τ : Value} {P : PathElems} {τ_n out : Value}, Write τ P τ_n out →
      τ_n.AllValidLifetimes Γ → τ.AllValidLifetimes Γ → out.AllValidLifetimes Γ := by
  intro τ P τ_n out h
  induction h with
  | base _ hout => intro hn _; subst hout; exact hn
  | derefBox hv _ hout _ ih =>
      intro hn hτ
      subst hv hout
      rw [Value.AllValidLifetimes_box] at hτ ⊢
      exact ih hn hτ
  | derefMutBorrow hv _ hout _ ih =>
      intro hn hτ
      subst hv hout
      rw [Value.AllValidLifetimes_mutBorrow] at hτ ⊢
      exact ⟨hτ.1, hτ.2.1, ih hn hτ.2.2⟩
  | mutLoan hv _ hout _ ih =>
      intro hn hτ
      subst hv hout
      rw [Value.AllValidLifetimes_mutLoan] at hτ ⊢
      exact ⟨hτ.1, ih hn hτ.2⟩
  | derefShrBorrow hv _ hout _ ih =>
      intro hn hτ
      subst hv hout
      rw [Value.AllValidLifetimes_shrBorrow] at hτ ⊢
      exact ⟨hτ.1, ih hn hτ.2⟩
  | shrLoan hv _ hout _ ih =>
      intro hn hτ
      subst hv hout
      rw [Value.AllValidLifetimes_shrLoan] at hτ ⊢
      exact ⟨hτ.1, ih hn hτ.2⟩
  | resLoan hv _ hout _ ih =>
      intro hn hτ
      subst hv hout
      rw [Value.AllValidLifetimes_resLoan] at hτ ⊢
      exact ⟨hτ.1, hτ.2.1, hτ.2.2.1, ih hn hτ.2.2.2.1, hτ.2.2.2.2⟩
  | fieldTuple hv hget _ hout _ ih =>
      intro hn hτ
      subst hv hout
      rw [Value.AllValidLifetimes_tuple] at hτ ⊢
      exact Values.allValid_set (ih hn (Values.allValid_get hτ hget)) hτ
  | fieldCons hv hget _ hout _ ih =>
      intro hn hτ
      subst hv hout
      rw [Value.AllValidLifetimes_cons] at hτ ⊢
      exact Values.allValid_set (ih hn (Values.allValid_get hτ hget)) hτ

private theorem Env.allValid_lookup {Γ : LftCtx} {Ω : Env} {i : Nat} {τ : Value}
    (hΩ : Env.AllValidLifetimes Γ Ω) (hl : Ω.lookup i = some τ) : τ.AllValidLifetimes Γ := by
  obtain ⟨⟨x, τ'⟩, hget, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact hΩ _ (List.mem_of_getElem? hget)

theorem EnvWrite.allValid {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {τ_n : Value}
    (h : EnvWrite Ω π τ_n Ω') (hΩ : Env.AllValidLifetimes Γ Ω)
    (hn : τ_n.AllValidLifetimes Γ) : Env.AllValidLifetimes Γ Ω' := by
  obtain ⟨hl, hw, rfl⟩ := h
  have hτ' := Write.allValid hw hn (Env.allValid_lookup hΩ hl)
  intro q hq
  unfold Env.update at hq
  split at hq
  · rcases List.mem_or_eq_of_mem_set hq with hq | rfl
    · exact hΩ q hq
    · exact hτ'
  · exact hΩ q hq

private theorem LftDead.eq_none_of_valid {Γ : LftCtx} {α : Option Lifetime}
    (hd : LftDead Γ α) (hv : LftLiveOpt Γ α) : α = none := by
  cases hd with
  | mem hn => exact absurd hv hn
  | empty => rfl

private theorem LftLiveNonempty.freshBelow {Γ : LftCtx} {γ : Lifetime} :
    ∀ {α : Option Lifetime}, LftLiveNonempty Γ α → LftLiveNonempty (Γ.freshBelow γ) α
  | none, h => h.elim
  | some _, h => Finset.mem_insert_of_mem h

theorem Access.freshBelow {Γ : LftCtx} {γ : Lifetime} :
    ∀ {τ : Value} {ps : List Proj} {k : Capa} {τ' : Value} {ps' : PathElems},
      Access Γ τ ps k τ' ps' → (k = .mut ∨ k = .immut) → τ.AllValidLifetimes Γ →
        Access (Γ.freshBelow γ) τ ps k τ' ps' := by
  intro τ ps k τ' ps' h
  induction h with
  | base h₁ h₂ h₃ => intro _ _; exact .base h₁ h₂ h₃
  | derefBox hv h₁ h₂ _ ih =>
      intro hk hτ
      subst hv
      rw [Value.AllValidLifetimes_box] at hτ
      exact .derefBox rfl h₁ h₂ (ih hk hτ)
  | derefMutBorrow hv h₁ h₂ _ _ ih =>
      intro hk hτ
      subst hv
      rw [Value.AllValidLifetimes_mutBorrow] at hτ
      refine .derefMutBorrow rfl h₁ h₂ ?_ (ih hk hτ.2.2)
      rcases hk with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  | derefSharedBorrow hv h₁ h₂ hcap _ ih =>
      intro hk hτ
      subst hv
      rw [Value.AllValidLifetimes_shrBorrow] at hτ
      refine .derefSharedBorrow rfl h₁ h₂ ?_ (ih hk hτ.2)
      rcases hk with rfl | rfl
      · rcases hcap with h | ⟨β, h, -⟩
        · cases h
        · cases h
      · exact Or.inl rfl
  | enterMutableLoan hv hdead h₁ h₂ _ ih =>
      intro hk hτ
      subst hv
      rw [Value.AllValidLifetimes_mutLoan] at hτ
      rw [LftVar.monadLift_eq_ofOpt, LftLiveOptV_ofOpt] at hτ
      have hnone := LftDead.eq_none_of_valid hdead hτ.1
      subst hnone
      exact .enterMutableLoan rfl .empty h₁ h₂ (ih hk hτ.2)
  | enterSharedLoan hv hne h₁ h₂ _ ih =>
      intro hk hτ
      subst hv
      rw [Value.AllValidLifetimes_shrLoan] at hτ
      exact .enterSharedLoan rfl hne h₁ h₂ (ih hk hτ.2)
  | enterReservedLoan hv hlive _ h₁ h₂ _ ih =>
      intro hk hτ
      subst hv
      rw [Value.AllValidLifetimes_resLoan] at hτ
      refine .enterReservedLoan rfl hlive.freshBelow ?_ h₁ h₂ (ih hk hτ.2.2.2.1)
      rcases hk with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  | fieldTuple hv hget h₁ h₂ _ ih =>
      intro hk hτ
      subst hv
      rw [Value.AllValidLifetimes_tuple] at hτ
      exact .fieldTuple rfl hget h₁ h₂ (ih hk (Values.allValid_get hτ hget))
  | fieldCons hv hget h₁ h₂ _ ih =>
      intro hk hτ
      subst hv
      rw [Value.AllValidLifetimes_cons] at hτ
      exact .fieldCons rfl hget h₁ h₂ (ih hk (Values.allValid_get hτ hget))

theorem EnvAccess.freshBelow {Γ : LftCtx} {γ : Lifetime} {Ω : Env} {p : Place} {k : Capa}
    {τ' : Value} {π : Path} (hk : k = .mut ∨ k = .immut) (h : EnvAccess Γ Ω p k τ' π)
    (hΩ : Env.AllValidLifetimes Γ Ω) : EnvAccess (Γ.freshBelow γ) Ω p k τ' π := by
  obtain ⟨hf, hl, ha, hπ⟩ := h
  exact .base hf hl (Access.freshBelow ha hk (Env.allValid_lookup hΩ hl)) hπ

theorem EvalOp.freshBelow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {γ : Lifetime} :
    ∀ {Ω : Env} {op : Operand} {τ : Value} {Ω' : Env},
      EvalOp D Δ Γ Ω op τ Ω' → Env.AllValidLifetimes Γ Ω →
        EvalOp D Δ (Γ.freshBelow γ) Ω op τ Ω' ∧ Env.AllValidLifetimes Γ Ω' := by
  intro Ω op τ Ω' h
  induction h with
  | move hop hacc hm hw =>
      intro hΩ
      exact ⟨.move hop (EnvAccess.freshBelow (Or.inl rfl) hacc hΩ) hm hw,
        hw.allValid hΩ (Value.AllValidLifetimes_bot.mpr trivial)⟩
  | copy hop hacc hc hΩ' =>
      intro hΩ
      subst hΩ'
      exact ⟨.copy hop (EnvAccess.freshBelow (Or.inr rfl) hacc hΩ) hc rfl, hΩ⟩
  | lit hop hτ hΩ' =>
      intro hΩ
      subst hΩ'
      exact ⟨.lit hop hτ rfl, hΩ⟩
  | literalValue hop hτ hΩ' =>
      intro hΩ
      subst hΩ'
      exact ⟨.literalValue hop hτ rfl, hΩ⟩
  | tuple hop hτ henvs h0 hlast htypes _ ih =>
      intro hΩ
      rename_i Ωs _
      have hvalid : ∀ i (hi : i < Ωs.length), Env.AllValidLifetimes Γ Ωs[i] := by
        intro i
        induction i with
        | zero => intro _; simpa [h0] using hΩ
        | succ i ihi =>
            intro hi
            exact (ih i (by omega) (ihi (by omega))).2
      refine ⟨.tuple hop hτ henvs h0 hlast htypes
        (fun i hi => (ih i hi (hvalid i (by omega))).1), ?_⟩
      rw [← hlast]
      exact hvalid _ (by omega)
  | cons hop hτ hdecl hn hlα hlτ hαs hwτ henvs h0 hlast htypes _ hf hlenf hcompat ih =>
      intro hΩ
      rename_i Ωs T_d hsteps
      have hvalid : ∀ i (hi : i < Ωs.length), Env.AllValidLifetimes Γ Ωs[i] := by
        intro i
        induction i with
        | zero => intro _; simpa [h0] using hΩ
        | succ i ihi =>
            intro hi
            exact (ih i (by omega) (ihi (by omega))).2
      refine ⟨.cons hop hτ hdecl hn hlα hlτ (fun α hα => Finset.mem_insert_of_mem (hαs α hα))
        hwτ henvs h0 hlast htypes (fun i hi => (ih i hi (hvalid i (by omega))).1) hf hlenf
        hcompat, ?_⟩
      rw [← hlast]
      exact hvalid _ (by omega)

/-- Only `γ` itself (or a dead lifetime) is below the fresh lifetime, when `γ` is
    placed below a set of live lifetimes. -/
theorem LftLe.freshBelowOn_to_fresh {Γ : LftCtx} {γ : Lifetime} {S : Finset Lifetime}
    (hγ : γ ∉ Γ.live) (hS : S ⊆ Γ.live)
    {a b : Option Lifetime} (hle : LftLe (Γ.freshBelowOn γ S) a b) (hb : b = some γ) :
    a = some γ ∨ LftDead (Γ.freshBelowOn γ S) a := by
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
        exact hγ (hS hl)
  | trans _ _ ih₁ ih₂ =>
      rcases ih₂ hb with hc | hc
      · exact ih₁ hc
      · exact Or.inr (hc.leDead (by assumption))
  | deadLe hd => exact Or.inr hd

theorem LftCtx.killSet_freshBelowOn {Γ : LftCtx} {γ : Lifetime} {S : Finset Lifetime}
    (hγ : γ ∉ Γ.live) (hS : S ⊆ Γ.live) :
    (Γ.freshBelowOn γ S).killSet {γ} = Γ := by
  have hbelow : ∀ β ∈ Γ.live,
      ¬ LftLe (Γ.freshBelowOn γ S) (some β) (some γ) := by
    intro β hβ hle
    rcases LftLe.freshBelowOn_to_fresh hγ hS hle rfl with h | h
    · cases h
      exact hγ hβ
    · cases h with
      | mem hn => exact hn (Finset.mem_insert_of_mem (Finset.mem_union_left _ hβ))
  ext x
  · simp only [LftCtx.killSet, LftCtx.freshBelowOn, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_union, Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨rfl | hx | hx, hn⟩
      · exact absurd (.refl rfl) hn
      · exact hx
      · exact hS hx
    · intro hx
      exact ⟨Or.inr (Or.inl hx), hbelow x hx⟩
  · simp only [LftCtx.killSet, LftCtx.freshBelowOn, Finset.mem_filter, Finset.mem_singleton,
      exists_eq_left]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hbelow x (Γ.frozenLive hx)⟩⟩
  · simp only [LftCtx.killSet, LftCtx.freshBelowOn, Finset.mem_filter, Finset.mem_union,
      Finset.mem_image, Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨hx | ⟨l, _, rfl⟩, hn⟩
      · exact hx
      · exact absurd (Or.inl (.refl rfl)) hn
    · intro hx
      exact ⟨Or.inl hx, fun h => h.elim (hbelow _ (Γ.liveValid x hx).1)
        (hbelow _ (Γ.liveValid x hx).2)⟩

theorem LftCtx.endableLifetimeCtx_freshBelowOn {Γ : LftCtx} {γ : Lifetime}
    {S : Finset Lifetime} (hγ : γ ∉ Γ.live) (hS : S ⊆ Γ.live) :
    EndableLifetimeCtx (Γ.freshBelowOn γ S) {γ} := by
  rintro ⟨α, hα, hdead⟩
  have hα' : α ∈ ((Γ.freshBelowOn γ S).killSet {γ}).live := by
    rw [LftCtx.killSet_freshBelowOn hγ hS]
    exact Γ.frozenLive hα
  cases hdead with
  | mem hn => exact hn hα'

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- Two LLBC^α lifetime contexts with the same lifetime context and hidden
    lifetimes are equal. -/
theorem LftCtx.eq_of_toLftCtx {Γ Γ' : LftCtx} (h : Γ.toLftCtx = Γ'.toLftCtx)
    (hh : Γ.hidden = Γ'.hidden) : Γ = Γ' := by
  cases Γ
  cases Γ'
  cases h
  cases hh
  rfl

/-- `Γ` with a fresh lifetime `γ` placed below the lifetimes of `S` (a Lean-only
    proof-side context, see `BC.LftCtx.freshBelowOn`), keeping the hidden
    lifetimes; `γ` must not be hidden. -/
noncomputable def LftCtx.freshBelowOn (Γ : LftCtx) (γ : Lifetime) (S : Finset Lifetime)
    (hγ : γ ∉ Γ.hidden) : LftCtx where
  toLftCtx := Γ.toLftCtx.freshBelowOn γ S
  hidden := Γ.hidden
  hiddenLive := fun _ h =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Γ.hiddenLive h))
  hiddenFrozen := Γ.hiddenFrozen
  hiddenConstraints := by
    intro c hc hs
    rcases Finset.mem_union.mp hc with hc | hc
    · exact Γ.hiddenConstraints c hc hs
    · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hc
      exact absurd hs hγ

/-- The context `Eval-CallPtr` runs the callee in (proof side): `γ` below every
    live lifetime which is not hidden (Reorg-AddConstraint relates non-hidden
    lifetimes only). -/
noncomputable def LftCtx.freshBelow (Γ : LftCtx) (γ : Lifetime) (hγ : γ ∉ Γ.hidden) : LftCtx :=
  Γ.freshBelowOn γ (Γ.live \ Γ.hidden) hγ

theorem LftCtx.freshBelowOn_empty' (Γ : LftCtx) (γ : Lifetime) (hγ : γ ∉ Γ.hidden) :
    Γ.freshBelowOn γ ∅ hγ = Γ.addLive γ :=
  LftCtx.eq_of_toLftCtx (BC.LftCtx.freshBelowOn_empty _ _) rfl

theorem LftCtx.freshBelowOn_insert' {Γ : LftCtx} {γ l : Lifetime} {S : Finset Lifetime}
    (hγ : γ ∉ Γ.hidden) (hl : l ∈ Γ.live) (hS : S ⊆ Γ.live) :
    Γ.freshBelowOn γ (insert l S) hγ =
      (Γ.freshBelowOn γ S hγ).addConstraint ⟨γ, l⟩ (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ hl)) hγ :=
  LftCtx.eq_of_toLftCtx (BC.LftCtx.freshBelowOn_insert hl hS) rfl

/-- The BC view of `freshBelow(Γ, γ)` is the BC `freshBelow` of the BC view. -/
theorem LftCtx.toBC_freshBelow {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.hidden) :
    (Γ.freshBelow γ hγ).toBC = Γ.toBC.freshBelow γ := by
  apply BC.LftCtx.ext
  · simp only [LftCtx.toBC, LftCtx.freshBelow, LftCtx.freshBelowOn, BC.LftCtx.freshBelowOn,
      BC.LftCtx.freshBelow]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | hx | ⟨hx, -⟩, hn⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hn⟩
      · exact Or.inr ⟨hx, hn⟩
    · rintro (rfl | ⟨hx, hn⟩)
      · exact ⟨Or.inl rfl, hγ⟩
      · exact ⟨Or.inr (Or.inl hx), hn⟩
  · rfl
  · ext c
    change c ∈ (Γ.constraints ∪ (Γ.live \ Γ.hidden).image
        (fun l => (⟨γ, l⟩ : BC.LftConstraint))).filter
        (fun c => c.shorter ∉ Γ.hidden ∧ c.longer ∉ Γ.hidden) ↔
      c ∈ Γ.toBC.constraints ∪ Γ.toBC.live.image (fun l => (⟨γ, l⟩ : BC.LftConstraint))
    constructor
    · intro h
      obtain ⟨hmem, hs, hlo⟩ := Finset.mem_filter.mp h
      rcases Finset.mem_union.mp hmem with hc | hc
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hs, hlo⟩)
      · exact Finset.mem_union_right _ hc
    · intro h
      rcases Finset.mem_union.mp h with hc | hc
      · obtain ⟨hc, hs, hlo⟩ := Finset.mem_filter.mp hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hc, hs, hlo⟩
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hl, rfl⟩),
          hγ, (Finset.mem_sdiff.mp hl).2⟩

theorem LftCtx.killSet_freshBelow {Γ : LftCtx} {γ : Lifetime} (hγl : γ ∉ Γ.live)
    (hγ : γ ∉ Γ.hidden) : (Γ.freshBelow γ hγ).killSet {γ} = Γ := by
  apply LftCtx.eq_of_toLftCtx
  · exact BC.LftCtx.killSet_freshBelowOn hγl Finset.sdiff_subset
  · change Γ.hidden ∩ ((Γ.toLftCtx.freshBelowOn γ (Γ.live \ Γ.hidden)).killSet {γ}).live =
      Γ.hidden
    rw [BC.LftCtx.killSet_freshBelowOn hγl Finset.sdiff_subset]
    exact Finset.inter_eq_left.mpr Γ.hiddenLive

/-- **The reorganization before `Eval-CallPtr`**: introduce a fresh lifetime `γ`
    and place it below every live lifetime which is not hidden. The environment is
    unchanged. -/
theorem reorganization_freshBelow_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {γ : Lifetime} {Ω : Env} (hfresh : Γ.toLftCtx.fresh γ) (hγ : γ ∉ Γ.hidden)
    (hγΩ : γ ∉ Ω.lifetimesNL) (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Reorg D Δ Γ Ω (Γ.freshBelow γ hγ) Ω ∧ Env.SimInvariant D Δ (Γ.freshBelow γ hγ) [] Ω := by
  have hstep : ∀ S : Finset Lifetime, S ⊆ Γ.live \ Γ.hidden →
      Reorg D Δ Γ Ω (Γ.freshBelowOn γ S hγ) Ω ∧
        Env.SimInvariant D Δ (Γ.freshBelowOn γ S hγ) [] Ω := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        rw [LftCtx.freshBelowOn_empty']
        exact ⟨Reorg.single (DirectReorg.freshLifetime hfresh hγΩ rfl rfl),
          Env.SimInvariant.addLive hfresh hγΩ hinv⟩
    | insert l S _ ih =>
        intro hsub
        have hl : l ∈ Γ.live \ Γ.hidden := hsub (Finset.mem_insert_self _ _)
        have hS : S ⊆ Γ.live \ Γ.hidden := fun x hx => hsub (Finset.mem_insert_of_mem hx)
        obtain ⟨hr, hi⟩ := ih hS
        rw [LftCtx.freshBelowOn_insert' hγ (Finset.mem_sdiff.mp hl).1
          (fun x hx => (Finset.mem_sdiff.mp (hS hx)).1)]
        have hγ' : BC.LftLive (Γ.freshBelowOn γ S hγ).toBC γ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hγ⟩
        have hl' : BC.LftLive (Γ.freshBelowOn γ S hγ).toBC l :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_sdiff.mp hl).1), (Finset.mem_sdiff.mp hl).2⟩
        exact ⟨hr.trans (Reorg.single (DirectReorg.addConstraint hγ' hl' rfl rfl)),
          hi.addConstraint hγ' hl'⟩
  exact hstep _ (subset_refl _)

/-- **Ending the fresh lifetime of `Eval-CallPtr-Body-Return`.** The BC image
    does not mention `γ`, so it is its own end point, and the named bindings
    satisfy the relaxed endability of the pipeline. -/
theorem reorganization_endFresh_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {γ : Lifetime} {Ω : Env}
    (hγl : γ ∉ Γ.live) (hγ : γ ∉ Γ.hidden)
    (hinv : Env.SimInvariant D Δ (Γ.freshBelow γ hγ) [] Ω)
    (hendable : Env.EndableOrNoHard D Δ Γ Ω)
    (hnone : ∀ p ∈ Ω.toBC.bindings, p.2.noLifetimeFor Γ) :
    ∃ Ω', Reorg D Δ (Γ.freshBelow γ hγ) Ω Γ Ω' ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC := by
  have hk := LftCtx.killSet_freshBelow hγl hγ
  have hkBC : ((Γ.freshBelow γ hγ).killSet {γ}).toLftCtx = Γ.toLftCtx := by rw [hk]
  have hD := hinv.core.wellFormedAndLive.declsWf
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
  have hhid : {γ} ∩ (Γ.freshBelow γ hγ).hidden = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx, hxh⟩ := Finset.mem_inter.mp hx
    rw [Finset.mem_singleton.mp hx] at hxh
    exact hγ hxh
  obtain ⟨Ω', hreorg, hinv', hto⟩ :=
    reorganization_endLifetimes_sim_of hinv
      (BC.LftCtx.endableLifetimeCtx_freshBelowOn hγl Finset.sdiff_subset) hhid
      (by rw [hk]; exact hendable)
      (BC.Env.EndLifetimes.refl_of_noLifetime hinv.core.wellFormedAndLive.declsWf
        (by rw [hkBC]; exact hnone) hwfBC)
  rw [hk] at hreorg hinv'
  exact ⟨Ω', hreorg, hinv', hto⟩

end BorrowCheck.LLBCA

end
