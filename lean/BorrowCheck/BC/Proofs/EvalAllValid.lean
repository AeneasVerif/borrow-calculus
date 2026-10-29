module

public import BorrowCheck.BC.EvalStatement
public import BorrowCheck.BC.Proofs.AllValid
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.OpenClose
public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.BC.Proofs.SubstDead
public import BorrowCheck.BC.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.SigWellFormed
public import BorrowCheck.BC.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.Expand
public import BorrowCheck.BC.Proofs.ExpandFn

/-! # Evaluation preserves `valid(Ω)`

`Γ ⊢ valid(Ω)` (`Env.AllValidLifetimes`) is preserved by reorganizations
(`Reorg.allValid`) and by evaluation (operands, rvalues, statements and blocks):
every value written into the environment, and every value produced, has valid
lifetimes in the current lifetime context. Proof-only. -/

@[expose] public section

namespace BorrowCheck.BC

/-- A value reached by a place projection of a valid value is valid. -/
theorem Access.allValid {Γ Γ' : LftCtx} {τ τ' : Value} {ps : List Proj} {k : Capa}
    {Pi : PathElems} (h : Access Γ' τ ps k τ' Pi) (hτ : τ.AllValidLifetimes Γ) :
    τ'.AllValidLifetimes Γ := by
  induction h with
  | base _ he _ => subst he; exact hτ
  | derefBox hv _ _ _ ih =>
      subst hv
      exact ih (Value.AllValidLifetimes_box.mp hτ)
  | derefMutBorrow hv _ _ _ _ ih =>
      subst hv
      exact ih (Value.AllValidLifetimes_mutBorrow.mp hτ).2.2
  | derefSharedBorrow hv _ _ _ _ ih =>
      subst hv
      exact ih (Value.AllValidLifetimes_shrBorrow.mp hτ).2
  | enterMutableLoan hv _ _ _ _ ih =>
      subst hv
      exact ih (Value.AllValidLifetimes_mutLoan.mp hτ).2
  | enterSharedLoan hv _ _ _ _ ih =>
      subst hv
      exact ih (Value.AllValidLifetimes_shrLoan.mp hτ).2
  | enterReservedLoan hv _ _ _ _ _ ih =>
      subst hv
      exact ih (Value.AllValidLifetimes_resLoan.mp hτ).2.2.2.1
  | fieldTuple hv hg _ _ _ ih =>
      subst hv
      exact ih (Value.AllValidLifetimes_tuple.mp hτ _ (List.mem_of_getElem? hg))
  | fieldCons hv hg _ _ _ ih =>
      subst hv
      exact ih (Value.AllValidLifetimes_cons.mp hτ _ (List.mem_of_getElem? hg))

/-- A binding looked up in a valid environment is valid. -/
theorem Env.AllValidLifetimes.lookup {Γ : LftCtx} {Ω : Env} {i : Nat} {τ : Value}
    (hΩ : Env.AllValidLifetimes Γ Ω) (h : Ω.lookup i = some τ) : τ.AllValidLifetimes Γ := by
  cases hg : Ω.bindings[i]? with
  | none => simp [Env.lookup, hg] at h
  | some pair =>
      have he : pair.2 = τ := by simpa [Env.lookup, hg] using h
      exact he ▸ hΩ pair (List.mem_of_getElem? hg)

/-- A value accessed in a valid environment is valid. -/
theorem EnvAccess.allValid {Γ Γ' : LftCtx} {Ω : Env} {p : Place} {k : Capa} {τ : Value}
    {π : Path} (h : EnvAccess Γ' Ω p k τ π) (hΩ : Env.AllValidLifetimes Γ Ω) :
    τ.AllValidLifetimes Γ := by
  cases h with
  | base _ hl ha _ => exact ha.allValid (hΩ.lookup hl)

private theorem forall_mem_set {α : Type} {P : α → Prop} {xs : List α}
    {y : α} (hy : P y) (hx : ∀ x ∈ xs, P x) (i : Nat) :
    ∀ x ∈ xs.set i y, P x := by
  intro x hx'
  rcases List.mem_or_eq_of_mem_set hx' with h | h
  · exact hx x h
  · exact h ▸ hy

/-- Writing a valid value into a valid value gives a valid value. -/
theorem Write.allValid {Γ : LftCtx} {v new out : Value} {P : PathElems}
    (hw : Write v P new out) (hv : v.AllValidLifetimes Γ) (hn : new.AllValidLifetimes Γ) :
    out.AllValidLifetimes Γ := by
  induction hw with
  | base _ ho => subst ho; exact hn
  | derefBox hv₀ _ ho _ ih =>
      subst hv₀; subst ho
      exact Value.AllValidLifetimes_box.mpr (ih (Value.AllValidLifetimes_box.mp hv) hn)
  | derefMutBorrow hv₀ _ ho _ ih =>
      subst hv₀; subst ho
      have hv_u := Value.AllValidLifetimes_mutBorrow.mp hv
      exact Value.AllValidLifetimes_mutBorrow.mpr ⟨hv_u.1, hv_u.2.1, ih hv_u.2.2 hn⟩
  | derefShrBorrow hv₀ _ ho _ ih =>
      subst hv₀; subst ho
      have hv_u := Value.AllValidLifetimes_shrBorrow.mp hv
      exact Value.AllValidLifetimes_shrBorrow.mpr ⟨hv_u.1, ih hv_u.2 hn⟩
  | mutLoan hv₀ _ ho _ ih =>
      subst hv₀; subst ho
      have hv_u := Value.AllValidLifetimes_mutLoan.mp hv
      exact Value.AllValidLifetimes_mutLoan.mpr ⟨hv_u.1, ih hv_u.2 hn⟩
  | shrLoan hv₀ _ ho _ ih =>
      subst hv₀; subst ho
      have hv_u := Value.AllValidLifetimes_shrLoan.mp hv
      exact Value.AllValidLifetimes_shrLoan.mpr ⟨hv_u.1, ih hv_u.2 hn⟩
  | resLoan hv₀ _ ho _ ih =>
      subst hv₀; subst ho
      have hv_u := Value.AllValidLifetimes_resLoan.mp hv
      exact Value.AllValidLifetimes_resLoan.mpr
        ⟨hv_u.1, hv_u.2.1, hv_u.2.2.1, ih hv_u.2.2.2.1 hn, hv_u.2.2.2.2⟩
  | fieldTuple hv₀ hg _ ho _ ih =>
      subst hv₀; subst ho
      rw [Value.AllValidLifetimes_tuple] at hv ⊢
      exact forall_mem_set (P := fun v => Value.AllValidLifetimes Γ v)
        (ih (hv _ (List.mem_of_getElem? hg)) hn) hv _
  | fieldCons hv₀ hg _ ho _ ih =>
      subst hv₀; subst ho
      rw [Value.AllValidLifetimes_cons] at hv ⊢
      exact forall_mem_set (P := fun v => Value.AllValidLifetimes Γ v)
        (ih (hv _ (List.mem_of_getElem? hg)) hn) hv _

/-- Writing a valid value into a valid environment gives a valid environment. -/
theorem EnvWrite.allValid {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω') (hv : Env.AllValidLifetimes Γ Ω)
    (hn : new.AllValidLifetimes Γ) : Env.AllValidLifetimes Γ Ω' := by
  cases hw with
  | @base root out hl hwrite he =>
      subst Ω'
      cases hg : Ω.bindings[π.pos]? with
      | none => simp [Env.lookup, hg] at hl
      | some pair =>
          have hroot : pair.2 = root := by
            simpa [Env.lookup, hg] using hl
          have hout := hwrite.allValid (hroot ▸ hv pair (List.mem_of_getElem? hg)) hn
          simp only [Env.update, hg]
          exact forall_mem_set (P := fun p : String × Value => p.2.AllValidLifetimes Γ)
            (y := (pair.1, out)) hout hv π.pos

/-- `valid(Ω)` is monotone in the live lifetimes. -/
theorem Env.AllValidLifetimes.mono {Γ Γ' : LftCtx} {Ω : Env}
    (hmap : ∀ α, LftLive Γ α → LftLive Γ' α) (h : Env.AllValidLifetimes Γ Ω) :
    Env.AllValidLifetimes Γ' Ω :=
  fun p hp => (h p hp).mono hmap

/-- `valid(Ω)` survives any lifetime map applied to both the context and the
    environment. -/
theorem Env.AllValidLifetimes.substLifetimes {Γ : LftCtx} {Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.AllValidLifetimes Γ Ω) :
    Env.AllValidLifetimes (LftCtx.substLifetimes σ Γ) (Env.substLifetimes σ Ω) := by
  intro p hp
  simp only [Env.substLifetimes, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [Value.substLifetimes_eq_mapOpt]
  refine Value.AllValidLifetimes.mapOpt ?_ _ (h q hq)
  rintro (_ | a) ha
  · trivial
  · exact Finset.mem_image_of_mem σ ha

/-- Simplifying the conditional types on a symbolic value preserves `valid(Ω)`. -/
theorem Env.AllValidLifetimes.expandFn {Γ : LftCtx} {Ω : Env}
    (h : Env.AllValidLifetimes Γ Ω) (s : SymbolId) (b : Bool) :
    Env.AllValidLifetimes Γ (Ω.expandFn s b) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact Value.AllValidLifetimes.expandFn s b q.2 (h q hq)

/-- Ending lifetimes gives an environment valid in the target context. -/
theorem Env.EndLifetimes.allValid {D : DeclCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') : Env.AllValidLifetimes Γ Ω' := by
  cases Ω with
  | mk xs =>
      cases Ω' with
      | mk ys =>
          change List.Forall₂ _ xs ys at h
          change ∀ p ∈ ys, p.2.AllValidLifetimes Γ
          induction h with
          | nil => simp
          | cons hh _ ih =>
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hh.2.allValid_right
              · exact ih p hp

/-- **A reorganization step preserves `valid(Ω)`.** -/
theorem DirectReorg.allValid {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (he : DirectReorg D Δ Γ Ω Γ' Ω') (hv : Env.AllValidLifetimes Γ Ω) :
    Env.AllValidLifetimes Γ' Ω' := by
  cases he with
  | endLifetimes _ _ hend hΓ =>
      subst hΓ
      exact hend.allValid
  | equiv hle _ hΩ =>
      subst hΩ
      exact hv.mono hle.1
  | freshLifetime _ hΓ hΩ =>
      subst hΓ; subst hΩ
      exact hv.mono fun α h => Finset.mem_insert_of_mem h
  | addConstraint _ _ hΓ hΩ =>
      subst hΓ; subst hΩ
      exact Env.AllValidLifetimes.mono (Γ := Γ) (fun α h => h) hv
  | collapseLifetimes _ _ _ _ hΓ hΩ =>
      subst hΓ; subst hΩ
      exact hv.substLifetimes _
  | substLifetimes _ _ hΓ hΩ =>
      subst hΓ; subst hΩ
      exact hv.substLifetimes _
  | subtype hΓ _ hv' =>
      subst hΓ
      exact hv'
  | subtypeExists _ _ _ _ _ _ _ _ hv' hΓ =>
      subst hΓ
      exact hv'
  | freshSymbolic _ _ hwrite hΓ =>
      subst hΓ
      exact hwrite.allValid hv (.symbolic rfl)
  | addIfThenElseTrue _ ha _ hl _ hwrite hΓ =>
      subst hΓ
      exact hwrite.allValid hv (.ifThenElse rfl (ha.allValid hv) hl)
  | addIfThenElseFalse _ ha _ hl _ hwrite hΓ =>
      subst hΓ
      exact hwrite.allValid hv (.ifThenElse rfl hl (ha.allValid hv))

/-- **A reorganization preserves `valid(Ω)`.** -/
theorem Reorg.allValid {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (he : Reorg D Δ Γ Ω Γ' Ω') (hv : Env.AllValidLifetimes Γ Ω) :
    Env.AllValidLifetimes Γ' Ω' := by
  have key : ∀ {s t : LftCtx × Env},
      Relation.ReflTransGen (fun s t : LftCtx × Env =>
        DirectReorg D Δ s.1 s.2 t.1 t.2) s t →
      Env.AllValidLifetimes s.1 s.2 → Env.AllValidLifetimes t.1 t.2 := by
    intro s t h
    induction h with
    | refl => exact id
    | tail _ hstep ih => exact fun hs => hstep.allValid (ih hs)
  exact key he hv

/-- Copying a valid value gives a valid value. -/
theorem Copy.allValid {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value} (h : Copy Δ τ τ')
    (hτ : τ.AllValidLifetimes Γ) : τ'.AllValidLifetimes Γ := by
  induction h with
  | lit _ hv' => subst hv'; exact .lit rfl
  | var _ hv' _ => subst hv'; exact .var rfl
  | shrBorrow hv hv' => subst hv; subst hv'; exact hτ
  | tuple hv hv' hlen _ ih =>
      subst hv; subst hv'
      rw [Value.AllValidLifetimes_tuple, List.forall_mem_iff_getElem] at hτ ⊢
      intro i hi
      exact ih i (by omega) (hτ i (by omega))
  | shrLoan hv _ ih =>
      subst hv
      exact ih (Value.AllValidLifetimes_shrLoan.mp hτ).2
  | symbolic _ hv' => subst hv'; exact .symbolic rfl
  | ifThenElse hv hv' _ _ ih₀ ih₁ =>
      subst hv; subst hv'
      have h := Value.AllValidLifetimes_ifThenElse.mp hτ
      exact Value.AllValidLifetimes_ifThenElse.mpr ⟨ih₀ h.1, ih₁ h.2⟩
  | fnPtr hv hv' => subst hv; subst hv'; exact hτ

/-- Validity along a chain of evaluations threading environments. -/
private theorem chain_allValid {Γ : LftCtx} {n : Nat} {Ωs : List Env} {τs : List Value}
    (hΩ : Ωs.length = n + 1) (hτ : τs.length = n)
    (h0 : Env.AllValidLifetimes Γ (Ωs[0]'(by omega)))
    (ih : ∀ i (hi : i < n), Env.AllValidLifetimes Γ (Ωs[i]'(by omega)) →
      (τs[i]'(by omega)).AllValidLifetimes Γ ∧
        Env.AllValidLifetimes Γ (Ωs[i + 1]'(by omega))) :
    (∀ i (hi : i ≤ n), Env.AllValidLifetimes Γ (Ωs[i]'(by omega))) ∧
      ∀ i (hi : i < n), (τs[i]'(by omega)).AllValidLifetimes Γ := by
  have hall : ∀ i (hi : i ≤ n), Env.AllValidLifetimes Γ (Ωs[i]'(by omega)) := by
    intro i hi
    induction i with
    | zero => exact h0
    | succ i ihi => exact (ih i (by omega) (ihi (by omega))).2
  exact ⟨hall, fun i hi => (ih i hi (hall i (by omega))).1⟩

/-- **Operand evaluation preserves `valid(Ω)`** and produces a valid value. -/
theorem EvalOp.allValid {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {op : Operand} {τ : Value} (h : EvalOp D Δ Γ Ω op τ Ω')
    (hv : Env.AllValidLifetimes Γ Ω) :
    τ.AllValidLifetimes Γ ∧ Env.AllValidLifetimes Γ Ω' := by
  induction h with
  | move _ ha _ hw => exact ⟨ha.allValid hv, hw.allValid hv (.bot rfl)⟩
  | copy _ ha hc hΩ => subst hΩ; exact ⟨hc.allValid (ha.allValid hv), hv⟩
  | lit _ hτ hΩ => subst hτ; subst hΩ; exact ⟨.lit rfl, hv⟩
  | literalValue _ hτ hΩ => subst hτ; subst hΩ; exact ⟨.lit rfl, hv⟩
  | tuple _ hτ henvs h0 hlast htypes _ ih =>
      subst hτ
      obtain ⟨hall, hτs⟩ := chain_allValid henvs htypes (h0 ▸ hv) ih
      refine ⟨Value.AllValidLifetimes_tuple.mpr (List.forall_mem_iff_getElem.mpr
        fun i hi => hτs i (by omega)), ?_⟩
      rw [← hlast]
      exact hall _ (Nat.le_refl _)
  | cons _ hτ _ _ _ _ _ _ henvs h0 hlast htypes _ _ _ _ ih =>
      subst hτ
      obtain ⟨hall, hυs⟩ := chain_allValid henvs htypes (h0 ▸ hv) ih
      refine ⟨Value.AllValidLifetimes_cons.mpr (List.forall_mem_iff_getElem.mpr
        fun i hi => hυs i (by omega)), ?_⟩
      rw [← hlast]
      exact hall _ (Nat.le_refl _)

/-- **Rvalue evaluation preserves `valid(Ω)`** and produces a valid value. -/
theorem EvalRv.allValid {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {rv : Rvalue} {τ : Value} (hD : D.WellFormed) (h : EvalRv D Δ Γ Ω rv τ Ω')
    (hv : Env.AllValidLifetimes Γ Ω) :
    τ.AllValidLifetimes Γ ∧ Env.AllValidLifetimes Γ Ω' := by
  cases h with
  | op _ hop => exact hop.allValid hv
  | mutBorrow _ ha _ hp hβ hαβ hw hτ =>
      subst hτ
      exact ⟨.mutBorrow (α := some _) rfl hβ hp (ha.allValid hv),
        hw.allValid hv (.mutLoan (α := some _) rfl (hαβ.live hβ) hp)⟩
  | resBorrow _ hτ ha hα hβ _ _ _ hp hf hw =>
      subst hτ
      exact ⟨.resBorrow (α := some _) (β := some _) rfl hα hβ hp hf,
        hw.allValid hv (.resLoan (α := some _) (β := some _) rfl hα hβ hp (ha.allValid hv) hf)⟩
  | shrBorrowFresh _ ha hβ hαβ _ hc hw hτ =>
      subst hτ
      exact ⟨.shrBorrow (α := some _) rfl hβ hc,
        hw.allValid hv (.shrLoan (α := some _) rfl (hαβ.live hβ) (ha.allValid hv))⟩
  | shrBorrowBorrow _ _ hβ _ _ _ hc hτ hΩ =>
      subst hτ; subst hΩ
      exact ⟨.shrBorrow (α := some _) rfl hβ hc, hv⟩
  | shrBorrowLoan _ _ hβ _ _ _ hc hτ hΩ =>
      subst hτ; subst hΩ
      exact ⟨.shrBorrow (α := some _) rfl hβ hc, hv⟩
  | boolNot _ hop hτ =>
      subst hτ
      exact ⟨.lit rfl, (hop.allValid hv).2⟩
  | binOpArith _ h₁ h₂ hτ =>
      subst hτ
      exact ⟨.lit rfl, (h₂.allValid (h₁.allValid hv).2).2⟩
  | binOpCmp _ h₁ h₂ hτ =>
      subst hτ
      exact ⟨.lit rfl, (h₂.allValid (h₁.allValid hv).2).2⟩
  | binOpBoolCmp _ h₁ h₂ hτ =>
      subst hτ
      exact ⟨.lit rfl, (h₂.allValid (h₁.allValid hv).2).2⟩
  | new _ hop hτ =>
      subst hτ
      obtain ⟨h₁, h₂⟩ := hop.allValid hv
      exact ⟨Value.AllValidLifetimes_box.mpr h₁, h₂⟩
  | fnPtr _ hf _ _ hfresh hsig _ hαs _ hτs hwτs _ _ _ hτ hΩ =>
      subst hτ; subst hΩ
      refine ⟨?_, hv⟩
      rw [hsig, hf.fnSig_eq]
      refine FunDecl.sig_allValid hD hf ?_ (fun κ hκ => ?_)
        (fun τ hτ => (hτs τ hτ).allValid) (fun τ hτ => (hwτs τ hτ).closed)
      · have h := hfresh.mono (Y := Γ.lifetimes) fun x hx => by
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl hx)
        rw [← hfresh.1] at h
        exact h
      obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hκ
      exact (hαs α hα).liveOpt

/-- Validity along a chain of environments indexed by naturals. -/
private theorem chain_allValid_fun {Γ : LftCtx} {Ωs : Nat → Env} {m : Nat}
    (h0 : Env.AllValidLifetimes Γ (Ωs 0))
    (h : ∀ k < m, Env.AllValidLifetimes Γ (Ωs k) → Env.AllValidLifetimes Γ (Ωs (k + 1))) :
    ∀ k ≤ m, Env.AllValidLifetimes Γ (Ωs k) := by
  intro k hk
  induction k with
  | zero => exact h0
  | succ k ih => exact h k (by omega) (ih (by omega))

/-- `chain_allValid_fun`, shifted by one. -/
private theorem chain_allValid_fun' {Γ : LftCtx} {Ωs : Nat → Env} {m : Nat}
    (h1 : Env.AllValidLifetimes Γ (Ωs 1))
    (h : ∀ k < m, Env.AllValidLifetimes Γ (Ωs (k + 1)) →
      Env.AllValidLifetimes Γ (Ωs (k + 2))) :
    Env.AllValidLifetimes Γ (Ωs (m + 1)) :=
  chain_allValid_fun (Ωs := fun k => Ωs (k + 1)) h1 h m (Nat.le_refl _)

/-- The output type of a called function, instantiated at live arguments, is valid. -/
theorem FunDecl.substFunDecl_output_allValid {D : DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {Γ : LftCtx} {αs : List Lifetime}
    {τs : List Value} (hαs : ∀ α ∈ αs, LftLive Γ α)
    (hτs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) :
    (Value.substFunDecl f_d αs τs f_d.output).AllValidLifetimes Γ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hwdecl, _⟩ := hD.2 f f_d hf
  have hwo : f_d.output.WellFormed D f_d.tyVarCtx :=
    hwdecl _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hmap : αs.map (fun α => some (LftVar.free α)) = (αs.map some).map LftVar.ofOpt := by
    simp only [List.map_map, Function.comp_def, LftVar.ofOpt, Option.map_some]
  unfold Value.substFunDecl
  rw [hmap]
  refine Value.substDecl_allValid f_d.output (Value.allValid_own (hwo.closed _)) ?_ hτs
  intro α hα
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
  exact hαs a ha

/-- **Evaluating a statement which is neither a `switch`, a `match` nor a `loop`
    preserves `valid(Ω)`**: its outcomes are exactly determined by the rule, and
    every value it writes is valid. -/
theorem EvalStmt.allValid_of_simple {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {s : Statement} {Out : Set Outcome} (hD : D.WellFormed) (he : EvalStmt D Δ Γ Ω s Out)
    (hsw : ∀ p bs fb, s ≠ .switch p bs fb) (hm : ∀ p bs, s ≠ .match p bs)
    (hl : ∀ b, s ≠ .loop b) (hv : Env.AllValidLifetimes Γ Ω) :
    ∀ r Γ' Ω', Outcome.state r Γ' Ω' ∈ Out → Env.AllValidLifetimes Γ' Ω' := by
  intro r Γ' Ω' ho
  cases he with
  | assign _ hrv ha _ _ hw hOut =>
      subst hOut
      cases ho
      obtain ⟨hτ, hv₁⟩ := hrv.allValid hD hv
      exact hw.allValid hv₁ hτ
  | abort _ hOut => subst hOut; exact ho.elim
  | nop _ hOut => subst hOut; cases ho; exact hv
  | «return» _ hOut => subst hOut; cases ho; exact hv
  | «break» _ hOut => subst hOut; cases ho; exact hv
  | «continue» _ hOut => subst hOut; cases ho; exact hv
  | free _ _ _ _ hw hOut =>
      subst hOut
      cases ho
      exact hw.allValid hv (.bot rfl)
  | call _ hf _ _ hm₁ _ hαs hτs _ _ _ _ h0 hops _ hτ ha _ _ hw hOut =>
      subst hOut
      cases ho
      have hall := chain_allValid_fun (h0 ▸ hv) fun k hk hk' =>
        (hops k hk _ (List.getElem?_eq_getElem (by omega))).allValid hk' |>.2
      have hτv : (Value.substFunDecl _ _ _ _).AllValidLifetimes Γ :=
        FunDecl.substFunDecl_output_allValid hD hf hαs fun τ hτ' => (hτs τ hτ').allValid
      rw [← hτ] at hτv
      exact hw.allValid (hall _ (Nat.le_refl _)) hτv
  | callPtr _ h0 hop _ _ _ _ _ _ _ _ hout hm₁ _ hops _ _ _ _ hw hOut =>
      subst hOut
      cases ho
      have h1 := (hop.allValid (h0 ▸ hv)).2
      have hall := chain_allValid_fun' h1 fun k hk hk' =>
        (hops k hk _ (List.getElem?_eq_getElem (by omega))).allValid hk' |>.2
      exact hw.allValid hall hout.allValid
  | switch hs => exact absurd hs (hsw _ _ _)
  | matchCons hs => exact absurd hs (hm _ _)
  | matchAdt hs => exact absurd hs (hm _ _)
  | loop hs => exact absurd hs (hl _)
  | switchSymbolic hs => exact absurd hs (hsw _ _ _)

/-- The initial environment of a well-formed function body is valid in its
    signature context. -/
theorem FunDecl.env_allValid {D : DeclCtx} {f_d : FunDecl} (hwf : f_d.WellFormed D)
    (h : ∀ c ∈ f_d.lifetimeConstraints, c.shorter ∈ f_d.lifetimes ∧ c.longer ∈ f_d.lifetimes) :
    Env.AllValidLifetimes (f_d.lftCtx h) f_d.env := by
  obtain ⟨_, _, _, _, hbound, _, _, _, _, hwdecl, _⟩ := hwf
  intro p hp
  simp only [FunDecl.env, List.mem_append, List.mem_map, List.mem_reverse,
    List.mem_singleton] at hp
  rcases hp with (⟨q, _, rfl⟩ | hp) | rfl
  · exact .bot rfl
  · have hτ : p.2 ∈ f_d.inputs.map Prod.snd ++ [f_d.output] :=
      List.mem_append_left _ (List.mem_map_of_mem hp)
    have hwτ : p.2.WellFormed D f_d.tyVarCtx := hwdecl p.2 (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_append_left _ hp)))
    refine (Value.allValid_own (hwτ.closed _)).mono ?_
    intro α hα
    exact (hbound p.2 hτ).1 (Value.lifetimes_subset_allLifetimes _ hα)
  · exact .bot rfl

end BorrowCheck.BC
