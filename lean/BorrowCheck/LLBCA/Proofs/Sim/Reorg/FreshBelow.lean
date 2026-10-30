module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step
public import BorrowCheck.BC.Proofs.EvalAllValid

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

private theorem Env.allValid_lookup {Γ : LftCtx} {Ω : Env} {i : Nat} {τ : Value}
    (hΩ : Env.AllValidLifetimes Γ Ω) (hl : Ω.lookup i = some τ) : τ.AllValidLifetimes Γ := by
  obtain ⟨⟨x, τ'⟩, hget, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact hΩ _ (List.mem_of_getElem? hget)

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

/-- `Γ ∪ {γ ≤ l}` entails no new ordering from a lifetime other than `γ` when no constraint of
    `Γ` ends at `γ` and `l ≠ γ`; and such a lifetime is below `γ` only if it is dead. -/
private theorem lftLe_addConstraint_from_other {Γ : LftCtx} {γ l : Lifetime}
    (hγl : γ ∈ Γ.live) (hll : l ∈ Γ.live) (hγh : γ ∉ Γ.hidden)
    (hno : ∀ c ∈ Γ.constraints, c.longer ≠ γ)
    {x y : Option Lifetime} (h : BC.LftLe (Γ.addConstraint ⟨γ, l⟩ hγl hll hγh) x y) :
    x ≠ some γ → BC.LftLe Γ x y ∧ (y = some γ → BC.LftDead Γ x) := by
  induction h with
  | refl he =>
      intro hx
      exact ⟨.refl he, fun hy => absurd (he.trans hy) hx⟩
  | assum hc =>
      intro hx
      simp only [LftCtx.addConstraint, BC.LftCtx.addConstraint, Finset.mem_insert] at hc
      rcases hc with hc | hc
      case inl =>
        simp only [BC.LftConstraint.mk.injEq] at hc
        exact absurd (congrArg some hc.1) hx
      case inr =>
        exact ⟨.assum hc, fun hy => absurd (Option.some.inj hy) (hno _ hc)⟩
  | @trans _ z _ h₁ _ ih₁ ih₂ =>
      intro hx
      obtain ⟨k₁, d₁⟩ := ih₁ hx
      by_cases hz : z = some γ
      case pos =>
        have hd := d₁ hz
        exact ⟨.deadLe hd, fun _ => hd⟩
      case neg =>
        obtain ⟨k₂, d₂⟩ := ih₂ hz
        exact ⟨.trans k₁ k₂, fun hy => (d₂ hy).leDead k₁⟩
  | @deadLe a _ hd =>
      intro _
      have hd' : BC.LftDead Γ a := by
        cases hd with
        | empty => exact .empty
        | mem hn => exact .mem hn
      exact ⟨.deadLe hd', fun _ => hd'⟩

private theorem subset_foldl_union_init {β : Type} (f : β → Finset Lifetime) (l : List β)
    (s : Finset Lifetime) : s ⊆ l.foldl (fun acc a => acc ∪ f a) s := by
  induction l generalizing s with
  | nil => exact subset_refl _
  | cons u us ih => exact Finset.subset_union_left.trans (ih _)

private theorem subset_foldl_union_of_mem {β : Type} (f : β → Finset Lifetime) {l : List β}
    {a : β} (ha : a ∈ l) (s : Finset Lifetime) : f a ⊆ l.foldl (fun acc a => acc ∪ f a) s := by
  induction l generalizing s with
  | nil => cases ha
  | cons u us ih =>
      rcases List.mem_cons.mp ha with rfl | ha
      case inl =>
        simp only [List.foldl_cons]
        exact Finset.subset_union_right.trans (subset_foldl_union_init f us _)
      case inr => exact ih ha _

/-- `cross` agrees in two contexts which agree on the orderings between lifetimes other than
    `γ`, for a mode lifetime and a crossed lifetime other than `γ`; the result is not
    `shared-exists(γ)`. -/
private theorem cross_congr_avoid {Γ Γ' : LftCtx} {γ : Lifetime}
    (h : ∀ a b : Option Lifetime, a ≠ some γ → b ≠ some γ → (BC.LftLe Γ a b ↔ BC.LftLe Γ' a b))
    {m : BC.ExtSubtypeMode} (hm : m ≠ .sharedExists (some γ)) {α₀ : Lifetime} (hα₀ : α₀ ≠ γ) :
    BC.ExtSubtypeMode.cross Γ m (some α₀) = BC.ExtSubtypeMode.cross Γ' m (some α₀) ∧
      BC.ExtSubtypeMode.cross Γ m (some α₀) ≠ .sharedExists (some γ) := by
  have hα : (some α₀ : Option Lifetime) ≠ some γ := fun he => hα₀ (Option.some.inj he)
  cases m with
  | regular => exact ⟨rfl, fun he => by cases he⟩
  | fnptr => exact ⟨rfl, fun he => by cases he⟩
  | sharedStrict => exact ⟨rfl, fun he => by cases he⟩
  | sharedExists ρ =>
      have hρ : ρ ≠ some γ := fun he => hm (by rw [he])
      simp only [BC.ExtSubtypeMode.cross]
      rw [propext (h ρ (some α₀) hρ hα), propext (h (some α₀) ρ hα hρ)]
      refine ⟨rfl, ?_⟩
      split_ifs
      case pos => exact fun he => hρ (BC.ExtSubtypeMode.sharedExists.inj he)
      case pos => exact fun he => hα (BC.ExtSubtypeMode.sharedExists.inj he)
      case neg => exact fun he => by cases he

/-- `shared_hidden_constraints` agrees in two contexts which agree on the orderings between
    lifetimes other than `γ`, for a value whose lifetimes (outside the layout annotations) are
    not `γ`, in a mode other than `shared-exists(γ)`. -/
private theorem sharedHiddenConstraints_congr_avoid {Γ Γ' : LftCtx} {γ : Lifetime}
    (h : ∀ a b : Option Lifetime, a ≠ some γ → b ≠ some γ → (BC.LftLe Γ a b ↔ BC.LftLe Γ' a b)) :
    ∀ (v : Value), γ ∉ v.lifetimesNL → ∀ (m : BC.ExtSubtypeMode), m ≠ .sharedExists (some γ) →
      Value.sharedHiddenConstraints Γ m v = Value.sharedHiddenConstraints Γ' m v := by
  have key : ∀ n, ∀ (v : Value), sizeOf v < n → γ ∉ v.lifetimesNL →
      ∀ (m : BC.ExtSubtypeMode), m ≠ .sharedExists (some γ) →
      Value.sharedHiddenConstraints Γ m v = Value.sharedHiddenConstraints Γ' m v := by
    intro n
    induction n with
    | zero => intro v hv; omega
    | succ n ih =>
        intro v hv hγ m hm
        by_cases hst : m = .sharedStrict
        case pos =>
          subst hst
          simp [Value.sharedHiddenConstraints]
        have hfold : ∀ (m' : BC.ExtSubtypeMode) (vs : List Value), m' ≠ .sharedExists (some γ) →
            sizeOf vs < sizeOf v →
            (∀ w ∈ vs, γ ∉ w.lifetimesNL) →
            vs.foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ m' w) ∅ =
              vs.foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ' m' w) ∅ := by
          intro m' vs hm' hvs hγs
          apply List.foldl_ext
          intro acc w hw
          have := List.sizeOf_lt_of_mem hw
          rw [ih w (by omega) (hγs w hw) m' hm']
        have hsub : ∀ {w : Value}, w.lifetimesNL ⊆ v.lifetimesNL → γ ∉ w.lifetimesNL :=
          fun hw hγw => hγ (hw hγw)
        cases v with
        | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
        | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | fnPtr =>
            simp [Value.sharedHiddenConstraints]
        | bot v_b τ =>
            cases v_b with
            | none => simp [Value.sharedHiddenConstraints]
            | some w =>
                simp only [Value.sharedHiddenConstraints]
                exact ih w (by simp at hv; omega) (hsub (by simp [Value.lifetimesNL])) m hm
        | box w =>
            simp only [Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) (hsub (by simp [Value.lifetimesNL])) m hm
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega)
              (hsub (fun x hx => by simp only [Value.lifetimesNL, Finset.mem_union]; tauto)) m hm
        | fakeMutLoan α w =>
            simp only [Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega)
              (hsub (fun x hx => by simp only [Value.lifetimesNL, Finset.mem_union]; tauto)) m hm
        | shrLoan vis ℓ α w =>
            simp only [Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega)
              (hsub (fun x hx => by simp only [Value.lifetimesNL, Finset.mem_union]; tauto)) m hm
        | activatedResBorrow α τ_p β τ_f w =>
            simp only [Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega)
              (hsub (fun x hx => by simp only [Value.lifetimesNL, Finset.mem_union]; tauto)) m hm
        | activatedResLoan α τ_p τ_c β τ_f w ηs =>
            simp only [Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega)
              (hsub (fun x hx => by simp only [Value.lifetimesNL, Finset.mem_union]; tauto)) m hm
        | ghost w ηs =>
            simp only [Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega)
              (hsub (fun x hx => by simp only [Value.lifetimesNL, Finset.mem_union]; tauto)) m hm
        | ifThenElse s b w τ_i_0 τ =>
            simp only [Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega)
              (hsub (fun x hx => by simp only [Value.lifetimesNL, Finset.mem_union]; tauto)) m hm
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            have hα₀ : α₀ ≠ γ := fun he => hγ (by simp [Value.lifetimesNL, he])
            obtain ⟨hc, hne⟩ := cross_congr_avoid h hm hα₀
            simp only [Value.sharedHiddenConstraints]
            rw [← hc]
            exact ih w (by simp at hv; omega)
              (hsub (fun x hx => by simp only [Value.lifetimesNL, Finset.mem_union]; tauto)) _ hne
        | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
            have hα₀ : α₀ ≠ γ := fun he => hγ (by simp [Value.lifetimesNL, he])
            obtain ⟨hc, hne⟩ := cross_congr_avoid h hm hα₀
            simp only [Value.sharedHiddenConstraints]
            rw [← hc]
            exact ih w (by simp at hv; omega)
              (hsub (fun x hx => by simp only [Value.lifetimesNL, Finset.mem_union]; tauto)) _ hne
        | tuple vs =>
            simp only [Value.sharedHiddenConstraints]
            exact hfold m vs hm (by simp) (fun w hw => hsub (by
              simp only [Value.lifetimesNL]
              exact subset_foldl_union_of_mem Value.lifetimesNL hw ∅))
        | adt T k cons αs? τs vs ηs =>
            have hγs : ∀ w ∈ vs, γ ∉ w.lifetimesNL := fun w hw => hsub (by
              simp only [Value.lifetimesNL]
              exact (subset_foldl_union_of_mem Value.lifetimesNL hw ∅).trans
                (Finset.subset_union_right.trans Finset.subset_union_left))
            match m, hm with
            | .sharedExists (some ρ), hm =>
                simp only [Value.sharedHiddenConstraints]
                rw [hfold _ vs hm (by simp; omega) hγs]
            | .sharedExists none, _ => simp [Value.sharedHiddenConstraints]
            | .sharedStrict, _ => exact absurd rfl hst
            | .regular, _ => simp [Value.sharedHiddenConstraints]
            | .fnptr, _ => simp [Value.sharedHiddenConstraints]
  intro v hγ m hm
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) hγ m hm

/-- `shc_closed` survives `Γ ∪ {γ ≤ l}` when `γ` does not occur in `Ω` (outside the layout
    annotations), no constraint of `Γ` ends at `γ`, and `l ≠ γ`: the recorded constraints are
    computed from lifetimes other than `γ`, on which the two contexts agree. -/
private theorem shcClosed_addConstraint_avoid {Γ : LftCtx} {Ω : Env} {γ l : Lifetime}
    (hγl : γ ∈ Γ.live) (hll : l ∈ Γ.live) (hγh : γ ∉ Γ.hidden)
    (hno : ∀ c ∈ Γ.constraints, c.longer ≠ γ) (hγΩ : γ ∉ Ω.lifetimesNL)
    (hshc : ShcClosed Γ Ω) : ShcClosed (Γ.addConstraint ⟨γ, l⟩ hγl hll hγh) Ω := by
  have hle : BC.Ctx.Le Γ (Γ.addConstraint ⟨γ, l⟩ hγl hll hγh) :=
    BC.Ctx.Le.addConstraint (Γ := Γ.toLftCtx) ⟨γ, l⟩ hγl hll
  have hiff : ∀ a b : Option Lifetime, a ≠ some γ → b ≠ some γ →
      (BC.LftLe (Γ.addConstraint ⟨γ, l⟩ hγl hll hγh) a b ↔ BC.LftLe Γ a b) :=
    fun a b ha _ => ⟨fun hab => (lftLe_addConstraint_from_other hγl hll hγh hno hab ha).1,
      fun hab => hle.lftLe hab⟩
  intro π_b ℓ α₀ τ₀ α τ π_l vis ρ v_l hb hα hl c hc
  have hα₀ : α₀ ≠ γ := fun he => hγΩ (EnvRead.lifetimesNL_subset hb (by
    simp [Value.lifetimesNL, he]))
  have hv : γ ∉ v_l.lifetimesNL := fun hγv => hγΩ (EnvRead.lifetimesNL_subset hl (by
    simp only [Value.lifetimesNL, Finset.mem_union]
    exact Or.inr hγv))
  rw [sharedHiddenConstraints_congr_avoid hiff v_l hv _
    (fun he => hα₀ (Option.some.inj (BC.ExtSubtypeMode.sharedExists.inj he)))] at hc
  exact hle.lftLe (hshc π_b ℓ α₀ τ₀ α τ π_l vis ρ v_l hb hα hl c hc)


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
        have hno : ∀ c ∈ (Γ.freshBelowOn γ S hγ).constraints, c.longer ≠ γ := by
          intro c hc he
          rcases Finset.mem_union.mp hc with hc | hc
          case inl => exact hfresh.1 (he ▸ (Γ.liveValid c hc).2)
          case inr =>
            obtain ⟨l', hl'', rfl⟩ := Finset.mem_image.mp hc
            exact hfresh.1 (he ▸ (Finset.mem_sdiff.mp (hS hl'')).1)
        have hshc₀ : ShcClosed (Γ.freshBelowOn γ S hγ) Ω := by
          simpa only [Env.consAnonList_nil] using hi.shcClosed
        exact ⟨hr.trans (Reorg.single (DirectReorg.addConstraint hγ' hl' rfl rfl)),
          hi.addConstraint hγ' hl' (shcClosed_addConstraint_avoid _ _ _ hno hγΩ hshc₀)⟩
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
    ∃ Γ' Ω', Γ.HiddenExt Γ' ∧ Reorg D Δ (Γ.freshBelow γ hγ) Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧ Ω'.toBC = Ω.toBC := by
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
  obtain ⟨Γ', Ω', hext, hreorg, hinv', hto⟩ :=
    reorganization_endLifetimes_sim_of hinv
      (BC.LftCtx.endableLifetimeCtx_freshBelowOn hγl Finset.sdiff_subset) hhid
      (by rw [hk]; exact hendable)
      (BC.Env.EndLifetimes.refl_of_noLifetime hinv.core.wellFormedAndLive.declsWf
        (by rw [hkBC]; exact hnone) hwfBC)
  rw [hk] at hext
  exact ⟨Γ', Ω', hext, hreorg, hinv', hto⟩

end BorrowCheck.LLBCA

end
