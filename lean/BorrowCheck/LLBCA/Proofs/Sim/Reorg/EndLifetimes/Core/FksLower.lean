module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargePreserve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsReorg
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

/-!
# `frozen_kill_steps` through the lowering steps of `Reorg-EndLifetimes`

The lowering families of `ReorgEnd` (`reports/bc3-assess-fks-phase.md` §1.2) write, at one path,
a node of the same shape whose stored lifetimes are lowered. They keep the killed-context form of
`frozen_kill_steps`, strengthened by the clause that ReorgEnd-MutableBorrow-Keep needs (T-cur): a
tracked mutable borrow whose current lifetime is dead and whose initial lifetime is live
satisfies the live form (`Env.FrozenKillStepsKeep`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Ξ : BC.LftCtx} {P : Finset Lifetime} {C : Lifetime → Finset Lifetime}

/-! ### Well-formed sets of variants in an environment (proof-only, round m637A) -/

/-- Every value read in `Ω` satisfies `Value.VariantsWf`: its sets of variants have well-formed BC
    views (what `Write.subtype_back_le` needs at the written root). -/
def Env.VariantsWf (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) : Prop :=
  ∀ π u, EnvRead Ω π u → u.VariantsWf D Δ.toBC

/-- Environment well-formedness gives it. -/
theorem Env.WellFormed.variantsWf {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {a : Bool}
    (h : Env.WellFormed D Δ Γ Ω a) : Env.VariantsWf D Δ Ω := by
  intro π u hr Q T n τs vs V hq _
  have hD := h.declsWf
  obtain ⟨Α', hw⟩ := (Env.wellFormed_read_at h.bindingsWf hr).read hq
  obtain ⟨-, ⟨T_d, -, -, hwf, -⟩, -⟩ := hw
  exact ⟨_, hwf⟩

/-- Local well-formedness of every binding, at any index and mode, gives it. -/
theorem Env.VariantsWf.of_bindings {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (hD : D.WellFormed)
    (h : ∀ p ∈ Ω.bindings, ∃ Α ad, p.2.WellFormed D Δ Γ Α ad) : Env.VariantsWf D Δ Ω := by
  intro π u hr Q T n τs vs V hq _
  cases hr with
  | base hl hrd =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hl
      obtain ⟨Α, ad, hw⟩ := h _ hmem
      obtain ⟨Α', hw'⟩ := hw.read (hrd.append hq) hD
      obtain ⟨-, ⟨T_d, -, -, hwf, -⟩, -⟩ := hw'
      exact ⟨_, hwf⟩

/-- The root of a binding satisfies `Value.VariantsWf`. -/
theorem Env.VariantsWf.root {Δ : TyVarCtx} {Ω : Env} {i : Nat} {root : Value}
    (h : Env.VariantsWf D Δ Ω) (hl : Ω.lookup i = some root) : root.VariantsWf D Δ.toBC :=
  h ⟨i, []⟩ root (.base hl (.base rfl rfl))

/-- A value which is not a set of variants and whose children satisfy `Value.VariantsWf`
    satisfies it. -/
theorem Value.VariantsWf.of_children {Δ : BC.TyVarCtx} {v : Value}
    (hv : ∀ T n τs vs V, v ≠ .variants T n τs vs V)
    (hc : ∀ e c, v.childAt e = some c → c.VariantsWf D Δ) : v.VariantsWf D Δ := by
  intro Q T n τs vs V hr hlt
  cases Q with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hv _ _ _ _ _)
  | cons e Q =>
      obtain ⟨c, hce, hcr⟩ := Read.cons_iff.mp hr
      exact hc e c hce Q _ _ _ _ _ hcr hlt

/-- A childless value which is not a set of variants satisfies `Value.VariantsWf`. -/
theorem Value.VariantsWf.of_leaf {Δ : BC.TyVarCtx} {v : Value}
    (hv : ∀ T n τs vs V, v ≠ .variants T n τs vs V) (hc : ∀ e, v.childAt e = none) :
    v.VariantsWf D Δ :=
  .of_children hv fun e c h => by simp [hc e] at h

theorem Value.VariantsWf.mutLoan {Δ : BC.TyVarCtx} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} : (Value.mutLoan vis ℓ α₀ α τ_f τs).VariantsWf D Δ :=
  .of_leaf (fun _ _ _ _ _ => nofun)
    (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)

theorem Value.VariantsWf.fakeMutLoan {Δ : BC.TyVarCtx} {α : Option Lifetime} {v : Value}
    (h : v.VariantsWf D Δ) : (Value.fakeMutLoan α v).VariantsWf D Δ :=
  .of_children (fun _ _ _ _ _ => nofun) (fun e c hc => by
    cases e with
    | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
    | loan => ?_
    simp only [Value.childAt, Option.some.injEq] at hc
    subst hc
    exact h)

theorem Value.VariantsWf.activatedResLoan {Δ : BC.TyVarCtx} {α β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Ty} {v : Value} (h : v.VariantsWf D Δ) :
    (Value.activatedResLoan α τ_p τ_c β τ_f v).VariantsWf D Δ :=
  .of_children (fun _ _ _ _ _ => nofun) (fun e c hc => by
    cases e with
    | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
    | loan => ?_
    simp only [Value.childAt, Option.some.injEq] at hc
    subst hc
    exact h)

/-- The loan written by ReservedBorrow-Activate satisfies `Value.VariantsWf` (it holds no set of
    variants). -/
theorem Value.resBorrowActivate_loan_variantsWf {Δ' : BC.TyVarCtx} {res_l vis : Bool}
    {ℓ : LoanId} {β₀ : Lifetime} {α_l β_l : Option Lifetime} {τ_p_l τ_f_l : BC.Ty}
    {τ_s_l : List BC.Ty} {v_c : Value} :
    (if res_l then
      Value.activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
        (if vis && β_l.isNone then
          .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
        else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else (if vis && β_l.isNone then
          .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
        else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)).VariantsWf D Δ' := by
  have hL : (if vis && β_l.isNone then
      Value.fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
    else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l).VariantsWf D Δ' := by
    by_cases hc : (vis && β_l.isNone) = true
    · rw [if_pos hc]
      exact Value.VariantsWf.mutLoan.fakeMutLoan
    · rw [if_neg hc]
      exact Value.VariantsWf.mutLoan
  cases res_l with
  | true => exact hL.activatedResLoan
  | false => exact hL

/-- A write through a nonempty path whose result is a set of variants crosses a set of variants
    with the same constructor, parameters and other variants. -/
theorem Write.variants_source {old new : Value} {S : PathElems} {T : String} {n : Nat}
    {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))}
    (hw : Write old S new (.variants T n τs vs V)) (hS : S ≠ []) :
    ∃ vs₀, old = .variants T n τs vs₀ V := by
  cases hw with
  | base hP _ => exact absurd hP hS
  | fieldVariants hv _ _ hout _ =>
      simp only [Value.variants.injEq] at hout
      obtain ⟨rfl, rfl, rfl, -, rfl⟩ := hout
      exact ⟨_, hv⟩
  | var _ _ hout _ | derefBox _ _ hout _ | derefMutBorrow _ _ hout _
  | cyclicMutBorrow _ _ hout _ | pinnedMutBorrow _ _ hout _ | virtualMutLoan _ _ hout _
  | fakeMutLoan _ _ hout _ | bot _ _ hout _ | deadMutBorrow _ _ hout _
  | deadShrBorrow _ _ hout _ | shrLoan _ _ hout _ | activatedResBorrow _ _ hout _
  | resLoan _ _ hout _ | activatedResLoan _ _ hout _ | cyclicResLoan _ _ hout _
  | fieldTuple _ _ _ hout _ | fieldAdt _ _ _ hout _ | ifThenElse _ _ hout _ => cases hout

/-- A write keeps `Value.VariantsWf` when the written value satisfies it: a write never changes the
    constructor, parameters and other variants of a set of variants it crosses. -/
theorem Write.variantsWf {Δ : BC.TyVarCtx} {source new target : Value} {P : PathElems}
    (hw : Write source P new target) (hs : source.VariantsWf D Δ) (hn : new.VariantsWf D Δ) :
    target.VariantsWf D Δ := by
  intro R T n τs vs V hr hlt
  rcases hw.read_cases hr with ⟨-, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, -, hSne, old, hold, hwo⟩
  · exact hs R _ _ _ _ _ hr₀ hlt
  · exact hn S _ _ _ _ _ hS hlt
  · obtain ⟨vs₀, rfl⟩ := hwo.variants_source hSne
    exact hs R _ _ _ _ _ hold hlt

/-- An environment write keeps `Env.VariantsWf` when the written value satisfies it. -/
theorem EnvWrite.variantsWf {Δ : TyVarCtx} {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω') (hΩ : Env.VariantsWf D Δ Ω) (hn : new.VariantsWf D Δ.toBC) :
    Env.VariantsWf D Δ Ω' := by
  intro q r hr
  rcases EnvWrite.read_cases hw hr with ⟨-, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, -, -, old, hold, hwo⟩
  · exact hΩ q r hr₀
  · exact hn.read hS
  · exact hwo.variantsWf (hΩ q old hold) hn

/-- `frozen_kill_steps` inside the phase, with the live form also at a tracked mutable borrow whose
    current lifetime is dead and whose initial lifetime is live (`reports/bc3-assess-fks-phase.md`
    §1.2, T-cur): what ReorgEnd-MutableBorrow-Keep needs to keep `frozen_kill_steps`. Lean-only
    mid-phase relation (design v16 §5.3, "Inside an End phase"; option (a2) of
    `reports/bc3-assess-tcur.md` §3.3). Its parameters are fixed at the phase start:
    - `Ξ`, the context of the phase's steps (`Env.hctx (kill(Γ, Α)) Ω`);
    - `P`, the protected lifetimes of the phase start (`Env.prot Γ Ω`, pre-kill `Γ`): the borrows
      protected at the phase start stay untracked through the phase;
    - `C α₀`, `α₀` and its hidden chain at the phase start (`chain Ω α₀`), the hidden lifetimes
      whose folds exempt a borrow of initial lifetime `α₀`. -/
def Env.FrozenKillStepsKeep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Ξ : BC.LftCtx)
    (P : Finset Lifetime) (C : Lifetime → Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    (α₀ ∈ Ω.hidden.toFinset \ P ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) ∧
    (¬ (∃ η ∈ C α₀, Ω.InsideFoldedHiding π_b η) ∨
      (α ≠ none ∧ BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀)) →
    (α = none ∨ (BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀) →
      HasType D Δ Ξ ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ (Ξ.killOpt (some α₀)) ∅ w τ_p)

/-- `Env.FrozenKillStepsKeep` against a fixed list `X` of hidden lifetimes. -/
def Env.FrozenKillStepsKeepX (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Ξ : BC.LftCtx)
    (P : Finset Lifetime) (C : Lifetime → Finset Lifetime) (X : List Lifetime) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    (α₀ ∈ X.toFinset \ P ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ X.toFinset)) ∧
    (¬ (∃ η ∈ C α₀, Ω.InsideFoldedHiding π_b η) ∨
      (α ≠ none ∧ BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀)) →
    (α = none ∨ (BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀) →
      HasType D Δ Ξ ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ (Ξ.killOpt (some α₀)) ∅ w τ_p)

/-- The clauses of `Env.FrozenKillStepsKeepX` at the mutable borrows read at `π ++ S`. -/
def Env.FrozenKillStepsKeepBelow (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Ξ : BC.LftCtx)
    (P : Finset Lifetime) (C : Lifetime → Finset Lifetime) (X : List Lifetime) (Ω : Env)
    (π : Path) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω (π ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath (π ++ S) ∧
    (α₀ ∈ X.toFinset \ P ∨
      (Ω.OutsideCurFrame (π ++ S) ∧ α₀ ∉ Γ.frozen ∪ X.toFinset)) ∧
    (¬ (∃ η ∈ C α₀, Ω.InsideFoldedHiding (π ++ S) η) ∨
      (α ≠ none ∧ BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀)) →
    (α = none ∨ (BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀) →
      HasType D Δ Ξ ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ (Ξ.killOpt (some α₀)) ∅ w τ_p)

/-- A fold hiding `α₀` or a lifetime of its chain makes a path inside a folded value hiding its
    chain (body-independent). -/
theorem Env.InsideFoldedHiding.toChain {Ω : Env} {π : Path} {α₀ η : Lifetime}
    (h : Ω.InsideFoldedHiding π η) (hη : η = α₀ ∨ η ∈ Env.chain Ω α₀) :
    Ω.InsideFoldedHidingChain π α₀ := by
  obtain ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hm⟩ := h
  refine ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, ?_⟩
  rcases hη with rfl | hc
  · exact .inl hm
  · exact .inr ⟨η, hm, hc⟩

/-- Conversely, a path inside a folded value hiding the chain of `α₀` is inside a folded value
    hiding `α₀` or a lifetime of its chain (body-independent). -/
theorem Env.InsideFoldedHidingChain.exists_hiding {Ω : Env} {π : Path} {α₀ : Lifetime}
    (h : Ω.InsideFoldedHidingChain π α₀) :
    ∃ η, (η = α₀ ∨ η ∈ Env.chain Ω α₀) ∧ Ω.InsideFoldedHiding π η := by
  obtain ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hm | ⟨η, hη, hc⟩⟩ := h
  · exact ⟨α₀, .inl rfl, π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hm⟩
  · exact ⟨η, .inr hc, π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩

/-- The kill-step condition, transported along an equality of the hidden lists as sets. -/
theorem Env.frozenKillCondK_congr {A B : List Lifetime} (h : ∀ a, a ∈ A ↔ a ∈ B)
    {P F : Finset Lifetime} {O O' : Prop} (ho : O → O') {α₀ : Lifetime}
    (hc : α₀ ∈ A.toFinset \ P ∨ (O ∧ α₀ ∉ F ∪ A.toFinset)) :
    α₀ ∈ B.toFinset \ P ∨ (O' ∧ α₀ ∉ F ∪ B.toFinset) := by
  have he : A.toFinset = B.toFinset := by
    ext a
    simp only [List.mem_toFinset, h]
  rw [he] at hc
  exact hc.imp_right fun h => ⟨ho h.1, h.2⟩

/-- **`frozen_kill_steps` before the post-phase eager ⊥-wrap** (Lean-only,
    `reports/bc3-assess-typedcontainer.md` §3): `Env.FrozenKillStepsV1` without the live form of a
    live borrow inside a folded value not hiding its initial lifetime (TC-L, false at the exit of
    `Reorg-EndLifetimes` until the wrap: TC1, TC3). The live form at a dead (or `∅`) view and the
    killed form are kept. -/
def Env.FrozenKillStepsPreWrap (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    (α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) ∧
    (¬ Ω.InsideFoldedHidingChain π_b α₀) →
    (α = none → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p)

/-- `Env.FrozenKillStepsV1` gives its pre-wrap part. -/
theorem Env.FrozenKillStepsV1.preWrap {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FrozenKillStepsV1 D Δ Γ Ω) : Env.FrozenKillStepsPreWrap D Δ Γ Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hp =>
    (h π_b ℓ α₀ α τ_p_0 τ_p w hp).imp (fun h₁ ha => h₁ (.inl ha)) id

/-- **`frozen_kill_steps` at the exit of the phase** from the mid-phase relation: in the context
    `Ξ = Env.hctx Γ Ω`, with `C` reading the chains of `Ω`, given the clauses of the borrows
    protected at the phase start (`hleave`: EST covers those that leave the protected set). -/
theorem Env.FrozenKillStepsKeep.frozenKillSteps {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {P : Finset Lifetime} {C : Lifetime → Finset Lifetime} {Ω : Env}
    (h : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω) (hΞ : Ξ = Env.hctx Γ Ω)
    (hC : ∀ α₀ η, η ∈ C α₀ → η = α₀ ∨ η ∈ Env.chain Ω α₀)
    (hleave : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), α₀ ∈ P →
      EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
      (α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
        (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) ∧
      (¬ Ω.InsideFoldedHidingChain π_b α₀) →
      (α = none → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
      (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p)) :
    Env.FrozenKillStepsPreWrap D Δ Γ Ω := by
  subst hΞ
  rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold⟩
  by_cases hP : α₀ ∈ P
  · exact hleave π_b ℓ α₀ α τ_p_0 τ_p w hP ⟨hr, hnv, hcond, hfold⟩
  have hcond' : α₀ ∈ Ω.hidden.toFinset \ P ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset) :=
    hcond.imp_left fun h => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, hP⟩
  have hfold' : ¬ (∃ η ∈ C α₀, Ω.InsideFoldedHiding π_b η) ∨
      (α ≠ none ∧ BC.LftDead (Env.hctx Γ Ω) α ∧ BC.LftLive (Env.hctx Γ Ω) α₀) := by
    refine .inl ?_
    have hn := hfold
    rintro ⟨η, hη, hi⟩
    exact hn (hi.toChain (hC α₀ η hη))
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond', hfold'⟩
  exact ⟨fun ha => h₁ (.inl ha), h₂⟩

/-- A lowering of the BC view of the written node lifts through a value write
    (`Write.subtype_back_at`, without its well-formedness premise, which it does not use). -/
theorem Write.subtype_back_le {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (hback : ∀ (Α : BC.LftSet), BC.Subtype D Δ.toBC Γ Α new.toBC old.toBC)
    (hvw : source.VariantsWf D Δ.toBC) :
    ∀ (Α : BC.LftSet), BC.Subtype D Δ.toBC Γ Α target.toBC source.toBC := by
  have hstep : ∀ {source child : Value} {e : PathElem} {P : PathElems} {out : Value},
      Read source (e :: P) out → source.childAt e = some child → Read child P out :=
    fun h hc => h.after_child hc
  induction hwrite generalizing old with
  | @ifThenElse source new target inner inner' s b τ_i_0 τ P Q hv hP hout hi ih =>
      subst_vars
      intro Α
      have hb := ih (hstep hread rfl) hback (hvw.step hread rfl) Α
      cases b with
      | false =>
          simpa only [Value.toBC, Bool.false_eq_true, if_false] using
            BC.SubtypeM.ifThenElse (s := s) rfl rfl (.reflOld rfl) hb
      | true =>
          simpa only [Value.toBC, if_true] using
            BC.SubtypeM.ifThenElse (s := s) rfl rfl hb (.reflOld rfl)
  | @resLoan source new target c c' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hi ih =>
      subst_vars
      intro Α
      cases res with
      | false =>
          cases vis with
          | false => exact .reflOld (by simp only [Value.toBC])
          | true => exact .reflOld (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          exact .resLoan rfl rfl (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
            (ih (hstep hread rfl) hback (hvw.step hread rfl) _) (.reflOld rfl)
  | @cyclicResLoan source new target c c' vis ℓ β₀ β f ts P Q hv hP hout hi ih =>
      subst_vars
      intro Α
      cases vis with
      | false => exact .reflOld (by simp only [Value.toBC])
      | true => exact .reflOld (by simp only [Value.toBC])
  | activatedResLoan hv hP hout hi ih | activatedResBorrow hv hP hout hi ih =>
      subst_vars
      intro Α
      exact .reflOld (by simp only [Value.toBC])
  | base hP hout =>
      subst_vars
      have heq := Read.det hread (.base rfl rfl)
      subst old
      exact hback
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | pinnedMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih =>
      subst_vars
      intro Α
      exact .reflOld (by simp only [Value.toBC])
  | derefBox hv hP hout hinner ih =>
      subst_vars
      intro Α
      simp only [Value.toBC]
      exact .box rfl rfl (ih (hstep hread rfl) hback (hvw.step hread rfl) Α)
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      intro Α
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.reflOld rfl) (.reflOld rfl) (ih (hstep hread rfl) hback (hvw.step hread rfl) _)
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      intro Α
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.reflOld rfl) (ih (hstep hread rfl) hback (hvw.step hread rfl) Α)
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      intro Α
      have hb := ih (hstep hread rfl) hback (hvw.step hread rfl)
      cases vis with
      | false => simpa only [Value.toBC] using hb Α
      | true =>
          simp only [Value.toBC]
          exact .shrLoanOld rfl rfl (.reflOld rfl) (hb (insert α Α))
  | @fieldTuple source new target inner inner' vs i P Q hv hget hP hout hinner ih =>
      subst_vars
      intro Α
      have hb := ih (hstep hread (by simpa [Value.childAt] using hget)) hback (hvw.step hread (by simpa [Value.childAt] using hget)) Α
      simp only [Value.toBC]
      refine .tuple rfl rfl (by simp) ?_
      intro j hj
      by_cases hji : j = i
      · subst j
        simpa only [List.getElem_map, List.getElem_set_self,
          (List.getElem?_eq_some_iff.mp hget).2] using hb
      · exact .reflOld (by simp [Ne.symm hji])
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      intro Α
      have hb := ih (hstep hread (by simpa [Value.childAt] using hget)) hback (hvw.step hread (by simpa [Value.childAt] using hget)) Α
      cases cons with
      | false =>
          cases αs with
          | none => exact .reflOld (by simp only [Value.toBC])
          | some hdr =>
              obtain ⟨αs, θ₀⟩ := hdr
              exact .reflOld (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          refine .cons rfl rfl rfl (fun _ _ => .reflOld rfl) (by simp) ?_
          intro j hj
          by_cases hji : j = i
          · subst j
            simpa only [List.getElem_map, List.getElem_set_self,
              (List.getElem?_eq_some_iff.mp hget).2] using hb
          · exact .reflOld (by simp [Ne.symm hji])
  | @fieldVariants source new target inner inner' T n τs vs V i P Q hv hget hP hout hinner ih =>
      subst_vars
      intro Α
      have hb := ih (hstep hread (by simpa [Value.childAt] using hget)) hback
        (hvw.step hread (by simpa [Value.childAt] using hget)) Α
      by_cases hn : n < V.length
      · obtain ⟨x, hwfV⟩ := hvw [] T n τs vs V (.base rfl rfl) hn
        simp only [Value.toBC]
        refine BC.SubtypeM.variants_set_fields_of_set hwfV (by simp) fun j hj _ => ?_
        by_cases hji : j = i
        · subst j
          simpa only [List.getElem_map, List.getElem_set_self,
            (List.getElem?_eq_some_iff.mp hget).2] using hb
        · exact .reflOld (by simp [Ne.symm hji])
      · simp only [Value.toBC, List.set_eq_of_length_le (by omega : V.length ≤ n)]
        exact .reflOld rfl

/-- Two nodes with the same children, entered the same way by the visible paths and by the paths
    visible up to folded values, neither a folded value: a lowering step writes one in place of
    the other. -/
structure Value.SameShape (old new : Value) : Prop where
  child : ∀ e, new.childAt e = old.childAt e
  visible : ∀ e, new.visibleChildAt e = old.visibleChildAt e
  upToFolded : ∀ e, new.upToFoldedChildAt e = old.upToFoldedChildAt e
  notFolded : ∀ T n αs τs υs ηs ζ φ,
    new ≠ .adt T n false αs τs υs ηs ζ φ ∧ old ≠ .adt T n false αs τs υs ηs ζ φ

theorem Value.SameShape.read {old new : Value} (h : old.SameShape new) {e : PathElem}
    {S : PathElems} {x : Value} : Read new (e :: S) x ↔ Read old (e :: S) x := by
  rw [Read.cons_iff, Read.cons_iff, h.child e]

theorem Value.SameShape.visibleAlong {old new : Value} (h : old.SameShape new) {e : PathElem}
    {S : PathElems} : new.VisibleAlong (e :: S) ↔ old.VisibleAlong (e :: S) := by
  rw [Value.visibleAlong_cons, Value.visibleAlong_cons, h.visible e]

theorem Value.SameShape.visibleAlongUpToFolded {old new : Value} (h : old.SameShape new)
    {e : PathElem} {S : PathElems} :
    new.VisibleAlongUpToFolded (e :: S) ↔ old.VisibleAlongUpToFolded (e :: S) := by
  rw [Value.visibleAlongUpToFolded_cons, Value.visibleAlongUpToFolded_cons, h.upToFolded e]

private theorem Path.ne_append_cons (π : Path) (e : PathElem) (S : PathElems) :
    π ≠ π ++ (e :: S) := by
  intro h
  have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
  simp at h'

theorem EnvWrite.visiblePath_below {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hs : old.SameShape new)
    (e : PathElem) (S : PathElems) :
    Ω'.VisiblePath (π ++ (e :: S)) ↔ Ω.VisiblePath (π ++ (e :: S)) := by
  rw [hw.visiblePath_append, hr.visiblePath_append, hs.visibleAlong]

theorem EnvWrite.insideFoldedHiding_below {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hs : old.SameShape new)
    (e : PathElem) (S : PathElems) {α₀ : Lifetime} :
    Ω'.InsideFoldedHiding (π ++ (e :: S)) α₀ ↔ Ω.InsideFoldedHiding (π ++ (e :: S)) α₀ := by
  have hr' : EnvRead Ω' π new := hw.read_written
  have hself := hw.insideFoldedHiding_iff π (Path.ne_append_cons π) (α₀ := α₀)
  constructor
  · intro h
    rcases h.append_cases hr' with h | ⟨a, e', S', r, hT, hra, hf⟩
    · exact (hself.mp h).append _
    · cases a with
      | nil =>
          obtain ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl, -⟩ := hf
          exact absurd (Read.det hra (.base rfl rfl)).symm ((hs.notFolded _ _ _ _ _ _ _ _).1)
      | cons a₀ a' =>
          rw [hT]
          exact Env.InsideFoldedHiding.of_read hr (hs.read.mp hra) hf
  · intro h
    rcases h.append_cases hr with h | ⟨a, e', S', r, hT, hra, hf⟩
    · exact (hself.mpr h).append _
    · cases a with
      | nil =>
          obtain ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl, -⟩ := hf
          exact absurd (Read.det hra (.base rfl rfl)).symm ((hs.notFolded _ _ _ _ _ _ _ _).2)
      | cons a₀ a' =>
          rw [hT]
          exact Env.InsideFoldedHiding.of_read hr' (hs.read.mpr hra) hf

theorem EnvWrite.insideFoldedNotHiding_below {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hs : old.SameShape new)
    (e : PathElem) (S : PathElems) {α₀ : Lifetime}
    (h : Ω'.InsideFoldedNotHiding (π ++ (e :: S)) α₀) :
    Ω.InsideFoldedNotHiding (π ++ (e :: S)) α₀ := by
  have hr' : EnvRead Ω' π new := hw.read_written
  obtain ⟨⟨fp, Q⟩, k, S₀, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrf, hη, hυ, hvυ⟩ := h
  obtain ⟨πp, πP⟩ := π
  change fp = πp at hpos
  subst hpos
  change πP ++ e :: S = Q ++ PathElem.field k :: S₀ at hQ
  have hnew : ∀ {P : PathElems}, P = πP →
      ¬ EnvRead Ω' ⟨fp, P⟩ (.adt T n false αs τs υs ηs ζ φ) := by
    rintro P rfl hrP
    exact (hs.notFolded _ _ _ _ _ _ _ _).1 (EnvRead.det hr' hrP)
  rcases List.append_eq_append_iff.mp hQ with ⟨a', hQa, hrest⟩ | ⟨c', hπc, hrest⟩
  · cases a' with
    | nil => exact hnew (P := Q) (by simpa using hQa) hrf |>.elim
    | cons a₀ a'' =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        subst hQa
        obtain ⟨v₁, hv₁, hrv⟩ := EnvRead.split hrf
        obtain rfl := EnvRead.det hv₁ hr'
        have hrsrc : EnvRead Ω ⟨fp, πP ++ e :: a''⟩ (.adt T n false αs τs υs ηs ζ φ) :=
          EnvRead.append hr (hs.read.mp hrv)
        have hvsrc : Ω.VisiblePathUpToFolded ⟨fp, πP ++ e :: a''⟩ := by
          have h₁ := (hw.visiblePathUpToFolded_append (e :: a'')).mp hvf
          exact (hr.visiblePathUpToFolded_append (e :: a'')).mpr
            ⟨h₁.1, hs.visibleAlongUpToFolded.mp h₁.2⟩
        exact ⟨⟨fp, πP ++ e :: a''⟩, k, S₀, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl,
          by simp, hvsrc, hrsrc, hη, hυ, hvυ⟩
  · cases c' with
    | nil => exact absurd hrf (hnew (by simpa using hπc.symm))
    | cons c₀ c'' =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        subst hπc
        rcases EnvWrite.read_cases hw hrf with ⟨hdisj, -⟩ | ⟨R, hR, -⟩ | ⟨R, hR, -, old_f, hold_f, hW⟩
        · exact absurd ⟨rfl, PathElem.field k :: c'', rfl⟩ hdisj.2
        · have h' : Q = Q ++ PathElem.field k :: c'' ++ R := congrArg Path.projs hR
          simp at h'
        · have hR' : R = PathElem.field k :: c'' := by
            have h' : Q ++ PathElem.field k :: c'' = Q ++ R := congrArg Path.projs hR
            simpa using h'.symm
          subst hR'
          cases hW with
          | base hP => cases hP
          | @fieldAdt v v_n out υ_f υ' T' n' cons' αs' τs' υs' ηs' ζ' φ' f projs Pi hv hf hP hout
              hwυ =>
              subst hv
              simp only [List.cons.injEq, PathElem.field.injEq] at hP
              obtain ⟨rfl, rfl⟩ := hP
              simp only [Value.adt.injEq] at hout
              obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hout
              rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hf).1] at hυ
              cases hυ
              obtain ⟨vr, hvr, hrvr⟩ := EnvRead.split (π₁ := PathElem.field k :: c'') hr
              obtain rfl := EnvRead.det hvr hold_f
              have hrold : Read υ_f c'' old := by
                obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hrvr
                simp only [Value.childAt] at hc
                rw [hf] at hc
                cases hc
                exact hcr
              have hvis : υ_f.VisibleAlong (c'' ++ e :: S) := by
                have h₁ := (hwυ.readback.visibleAlong_append (e :: S)).mp hvυ
                exact (hrold.visibleAlong_append (e :: S)).mpr
                  ⟨(hwυ.visibleAlong_iff c'' (fun e' S' h => by simp at h)).mp h₁.1,
                    hs.visibleAlong.mp h₁.2⟩
              exact ⟨⟨fp, Q⟩, k, c'' ++ e :: S, T, n, αs, τs, υs', ηs, ζ, φ, υ_f, rfl,
                by simp, (hw.visiblePathUpToFolded_iff ⟨fp, Q⟩ (fun e' S' h => by
                  have h' : Q = Q ++ PathElem.field k :: c'' ++ e' :: S' :=
                    congrArg Path.projs h
                  simp at h')).mp hvf, hold_f, hη, hf, hvis⟩
          | _ => simp_all

/-- **`frozen_kill_steps` (with the MB-Keep clause) across a lowering write**: the node at `π`
    is replaced by one of the same shape whose BC view is below the old one in
    `Γ ∪ {hidden(Ω), ∅}`. Above `π` the contents of the mutable borrows lower
    (`Write.subtype_back_le`), below it nothing changes; at `π` the clauses are given. -/
theorem Env.FrozenKillStepsKeep.write_lower {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω) {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hs : old.SameShape new)
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hvw : Env.VariantsWf D Δ Ω)
    (hat : ∀ ℓ α₀ α τ_p_0 τ_p w, new = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ¬ Ω'.VisiblePath π → (α₀ ∈ Ω.hidden.toFinset \ P ∨
        (Ω.OutsideCurFrame π ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) →
      (¬ (∃ η ∈ C α₀, Ω'.InsideFoldedHiding π η) ∨
        (α ≠ none ∧ BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀)) →
      (α = none ∨ (BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀) →
        HasType D Δ Ξ ∅ w τ_p) ∧
      (α ≠ none → HasType D Δ (Ξ.killOpt (some α₀)) ∅ w τ_p)) :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  have hout : ∀ ρ : Path, Ω'.OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ := by
    intro ρ
    cases hw with
    | base _ _ hΩ =>
        subst hΩ
        unfold Env.OutsideCurFrame
        rw [Env.curFrame_bindings_length_update]
  rintro π_b ℓ a₀ a p₀ p w ⟨hx, hnv, hcond, hfold⟩
  have hcond₀ : a₀ ∈ Ω.hidden.toFinset \ P ∨
      (Ω.OutsideCurFrame π_b ∧ a₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset) :=
    Env.frozenKillCondK_congr hhid (fun h => (hout _).mp h) hcond
  have hty : ∀ {K : BC.LftCtx} {u u₀ : Value}, (∀ Α, BC.Subtype D Δ.toBC K Α u.toBC u₀.toBC) →
      HasType D Δ K ∅ u₀ p → HasType D Δ K ∅ u p := by
    intro K u u₀ hle h
    unfold HasType at h ⊢
    exact (hle ∅).trans h
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    cases S with
    | nil =>
        have hπ : π ++ ([] : PathElems) = π := by
          obtain ⟨πp, πP⟩ := π
          change (⟨πp, πP ++ []⟩ : Path) = ⟨πp, πP⟩
          rw [List.append_nil]
        rw [hπ] at hx hnv hcond₀ hfold
        have hnew : new = .mutBorrow ℓ a₀ a p₀ p w := EnvRead.det hw.read_written hx
        exact hat ℓ a₀ a p₀ p w hnew hnv hcond₀ hfold
    | cons e S =>
        obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
        obtain rfl := EnvRead.det hv₁ hw.read_written
        have hx₀ : EnvRead Ω (π ++ (e :: S)) (.mutBorrow ℓ a₀ a p₀ p w) :=
          EnvRead.append hr (hs.read.mp hrx)
        have hnv₀ : ¬ Ω.VisiblePath (π ++ (e :: S)) :=
          fun h => hnv ((hw.visiblePath_below hr hs e S).mpr h)
        have hfold₀ : ¬ (∃ η ∈ C a₀, Ω.InsideFoldedHiding (π ++ (e :: S)) η) ∨
            (a ≠ none ∧ BC.LftDead Ξ a ∧ BC.LftLive Ξ a₀) :=
          hfold.imp_left ( fun hn ⟨η, hη, hi⟩ =>
            hn ⟨η, hη, (hw.insideFoldedHiding_below hr hs e S).mpr hi⟩)
        obtain ⟨h₁, h₂⟩ := hfks _ ℓ a₀ a p₀ p w ⟨hx₀, hnv₀, hcond₀, hfold₀⟩
        exact ⟨h₁, h₂⟩
  · have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
      fun e S h => hbelow ⟨e :: S, h⟩
    have hnv₀ : ¬ Ω.VisiblePath π_b := fun h => hnv ((hw.visiblePath_iff _ hρ).mpr h)
    have hfold₀ : ¬ (∃ η ∈ C a₀, Ω.InsideFoldedHiding π_b η) ∨
        (a ≠ none ∧ BC.LftDead Ξ a ∧ BC.LftLive Ξ a₀) :=
      hfold.imp_left ( fun hn ⟨η, hη, hi⟩ =>
        hn ⟨η, hη, (hw.insideFoldedHiding_iff _ hρ).mpr hi⟩)
    have hnh : a = none ∨ (BC.LftDead Ξ a ∧ BC.LftLive Ξ a₀) →
        a = none ∨ (BC.LftDead Ξ a ∧ BC.LftLive Ξ a₀) := id
    rcases EnvWrite.read_cases hw hx with ⟨-, hx₀⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
    · exact (hfks π_b ℓ a₀ a p₀ p w ⟨hx₀, hnv₀, hcond₀, hfold₀⟩).imp
        (fun h hα => h (hnh hα)) id
    · exact absurd ⟨S, hS⟩ hbelow
    · cases S with
      | nil => exact absurd rfl hSne
      | cons e S =>
          obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
          have hread₀ : Read w₀ S old := by
            obtain ⟨πp, πP⟩ := π
            obtain ⟨bp, bP⟩ := π_b
            have hpos : πp = bp := congrArg Path.pos hS
            have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
            subst hpos hprojs
            obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
            obtain rfl := EnvRead.det hm hy
            obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
            simp only [Value.childAt, Option.some.injEq] at hce
            subst hce
            exact hcs
          have hle : ∀ Α, BC.Subtype D Δ.toBC Ξ Α w.toBC w₀.toBC :=
            hw₀.subtype_back_le hread₀ hsub ((hvw _ _ hy).child (e := .deref) rfl)
          obtain ⟨hn₀, hs₀⟩ := hfks π_b ℓ a₀ a p₀ p w₀ ⟨hy, hnv₀, hcond₀, hfold₀⟩
          refine ⟨fun ha => hty hle (hn₀ (hnh ha)), fun ha => hty
            (fun Α => (hle Α).mono (BC.Ctx.Le.kill_self _ _)) (hs₀ ha)⟩

/-- `Env.FrozenKillStepsV1.of_cyclicSetsEq` with the MB-Keep clause. -/
theorem Env.FrozenKillStepsKeep.of_cyclicSetsEq {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold⟩
  obtain ⟨v, hv, he⟩ := EnvRead.cyclicSetsEq hr heq.symm
  simp only [Value.eraseCyclicSets] at he
  obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
  rw [heq.hidden, ← heq.outsideCurFrame_iff] at hcond
  have hfold₀ : ¬ (∃ η ∈ C α₀, Ω.InsideFoldedHiding π_b η) ∨
      (α ≠ none ∧ BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀) := by
    refine hfold.imp_left ( fun hn ⟨η, hη, hi⟩ => hn ⟨η, hη,
      Env.InsideFoldedHiding.of_prefixReads' (fun Q e S T n αs τs υs ηs ζ φ hP hrQ => ?_) hi⟩)
    obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hrQ heq
    cases x with
    | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
        simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
        obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := hex
        exact ⟨Q, e, S, τs, υs', hP, hx⟩
    | bot o τ =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | _ => simp [Value.eraseCyclicSets] at hex
  obtain ⟨hn, hs⟩ := h π_b ℓ α₀ α τ_p_0 τ_p u
    ⟨hv, fun hvis => hnv ((heq.visiblePath_iff π_b).mp hvis), hcond, hfold₀⟩
  have hnh : Ω'.InsideFoldedNotHiding π_b α₀ → Ω.InsideFoldedNotHiding π_b α₀ := by
    rintro ⟨ρ, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrQ, hη, hυ, hvυ⟩
    obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hrQ heq.symm
    cases x with
    | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
        simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
        obtain ⟨rfl, rfl, rfl, rfl, rfl, hυs, rfl, rfl, rfl⟩ := hex
        rw [Values.eraseCyclicSets_eq_map, Values.eraseCyclicSets_eq_map] at hυs
        have hk := congrArg (fun l => l[k]?) hυs
        simp only [List.getElem?_map, hυ, Option.map_some] at hk
        obtain ⟨υ', hυ', he'⟩ := Option.map_eq_some_iff.mp hk.symm
        refine ⟨ρ, k, S, T, n, αs, τs, υs', ηs, ζ, φ, υ', hpos, hQ,
          (heq.visiblePathUpToFolded_iff ρ).mpr hvf, hx, hη, hυ', ?_⟩
        rw [← Value.visibleAlong_eraseCyclicSets, he', Value.visibleAlong_eraseCyclicSets]
        exact hvυ
    | bot o τ =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | _ => simp [Value.eraseCyclicSets] at hex
  exact ⟨fun hα => (hn hα).of_eraseCyclicSets hu.symm,
    fun hα => (hs hα).of_eraseCyclicSets hu.symm⟩

/-! ### The lowering families

Each lowering rule of `ReorgEnd` (`reports/bc3-assess-fks-phase.md` §1.2) writes a node of the
same shape whose stored lifetimes are lowered, so its BC view lowers (Lft-Dead-Le, or the `end`
of a lifetime); MB-Keep on a tracked borrow uses the MB-Keep clause. The rules that move a
borrowed value (the give-backs and the cyclic conversions) are not lowerings. -/

theorem EnvWrite.hidden_mem_iff_of_eq {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (hh : new.hidden = old.hidden)
    (a : Lifetime) : a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := by
  have h := hw.hidden_perm hr
  rw [hh] at h
  exact ((List.perm_append_right_iff _).mp h).mem_iff

/-- `Env.WellFormed.readValue_hctx` in a context that `Env.hctx` keeps (the context of the phase,
    `Env.hctx (kill(Γ, Α)) Ω`, by idempotence). -/
theorem Env.WellFormed.readValue_ext {Δ : TyVarCtx} {Ω : Env}
    (hwf : Env.WellFormed D Δ Ξ Ω true) (hΞ : Env.hctx Ξ Ω = Ξ) {π : Path} {v : Value}
    (hr : EnvRead Ω π v) : ∃ Α : BC.LftSet, v.WellFormed D Δ Ξ Α true := by
  obtain ⟨Α, hv⟩ := hwf.readValue_hctx hr
  exact ⟨Α, hΞ ▸ hv⟩

/-! ### O1: the outer-view kill-steps along the phase (FKS v2, `reports/bc3-spec-fks-v2.md` R2)

The second conjunct of FKS v2 (a borrow outside the current frame whose initial lifetime is not
hidden and whose current lifetime `a` is not frozen keeps its kill-step at `a`), as a mid-phase
relation in the phase context `Ξ`, with the hidden lifetimes `X` of the phase start. -/

/-- `Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω` (O1). -/
def Env.OuterViewKillStepsAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Ξ : BC.LftCtx)
    (X : List Lifetime) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    Ω.OutsideCurFrame π_b → α₀ ∉ X → a ∉ X → (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
    HasType D Δ (Ξ.killOpt (some a)) ∅ w τ_p

/-- **O1 across a lowering write** (the twin of `Env.FrozenKillStepsKeep.write_lower`): above the
    written path the contents of the mutable borrows lower, below it nothing changes; at the path
    the clause is given. -/
theorem Env.OuterViewKillStepsAt.write_lower {Δ : TyVarCtx} {Γ : BC.LftCtx} {X : List Lifetime}
    {Ω Ω' : Env} (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω) {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hs : old.SameShape new)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hvw : Env.VariantsWf D Δ Ω)
    (hat : ∀ ℓ α₀ a τ_p_0 τ_p w, new = .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w →
      ¬ Ω'.VisiblePath π → Ω.OutsideCurFrame π → α₀ ∉ X → a ∉ X →
      (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) → HasType D Δ (Ξ.killOpt (some a)) ∅ w τ_p) :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  have hout : ∀ ρ : Path, Ω'.OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ := by
    intro ρ
    cases hw with
    | base _ _ hΩ =>
        subst hΩ
        unfold Env.OutsideCurFrame
        rw [Env.curFrame_bindings_length_update]
  intro π_b ℓ a₀ a p₀ p w hx hnv hoc hx₀ hxa haf
  have hoc₀ := (hout π_b).mp hoc
  have hty : ∀ {K : BC.LftCtx} {u u₀ : Value}, (∀ Α, BC.Subtype D Δ.toBC K Α u.toBC u₀.toBC) →
      HasType D Δ K ∅ u₀ p → HasType D Δ K ∅ u p := by
    intro K u u₀ hle h
    unfold HasType at h ⊢
    exact (hle ∅).trans h
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    cases S with
    | nil =>
        have hπ : π ++ ([] : PathElems) = π := by
          obtain ⟨πp, πP⟩ := π
          change (⟨πp, πP ++ []⟩ : Path) = ⟨πp, πP⟩
          rw [List.append_nil]
        rw [hπ] at hx hnv hoc₀
        have hnew : new = .mutBorrow ℓ a₀ (some a) p₀ p w := EnvRead.det hw.read_written hx
        exact hat ℓ a₀ a p₀ p w hnew hnv hoc₀ hx₀ hxa haf
    | cons e S =>
        obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
        obtain rfl := EnvRead.det hv₁ hw.read_written
        have hxo : EnvRead Ω (π ++ (e :: S)) (.mutBorrow ℓ a₀ (some a) p₀ p w) :=
          EnvRead.append hr (hs.read.mp hrx)
        have hnv₀ : ¬ Ω.VisiblePath (π ++ (e :: S)) :=
          fun h => hnv ((hw.visiblePath_below hr hs e S).mpr h)
        exact hO _ ℓ a₀ a p₀ p w hxo hnv₀ hoc₀ hx₀ hxa haf
  · have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
      fun e S h => hbelow ⟨e :: S, h⟩
    have hnv₀ : ¬ Ω.VisiblePath π_b := fun h => hnv ((hw.visiblePath_iff _ hρ).mpr h)
    rcases EnvWrite.read_cases hw hx with ⟨-, hxo⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
    · exact hO π_b ℓ a₀ a p₀ p w hxo hnv₀ hoc₀ hx₀ hxa haf
    · exact absurd ⟨S, hS⟩ hbelow
    · cases S with
      | nil => exact absurd rfl hSne
      | cons e S =>
          obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
          have hread₀ : Read w₀ S old := by
            obtain ⟨πp, πP⟩ := π
            obtain ⟨bp, bP⟩ := π_b
            have hpos : πp = bp := congrArg Path.pos hS
            have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
            subst hpos hprojs
            obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
            obtain rfl := EnvRead.det hm hy
            obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
            simp only [Value.childAt, Option.some.injEq] at hce
            subst hce
            exact hcs
          have hle : ∀ Α, BC.Subtype D Δ.toBC Ξ Α w.toBC w₀.toBC :=
            hw₀.subtype_back_le hread₀ hsub ((hvw _ _ hy).child (e := .deref) rfl)
          exact hty (fun Α => (hle Α).mono (BC.Ctx.Le.kill_self _ _))
            (hO π_b ℓ a₀ a p₀ p w₀ hy hnv₀ hoc₀ hx₀ hxa haf)

/-- **O1 across a give-back write** (round 32; the generalization of
    `Env.OuterViewKillStepsAt.write_lower` without `SameShape`): above the written path the BC
    views lower (`hsub`), so the contents of the mutable borrows there keep their kill-forms; at
    and below the path every outer non-visible subject of the written value (the landed borrows,
    K4 of `reports/bc3-inv-walk2.md` §4.3) is given (`hin`). -/
theorem Env.OuterViewKillStepsAt.write_giveBack {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} {Ω Ω' : Env} (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω) {π : Path}
    {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hvw : Env.VariantsWf D Δ Ω)
    (hin : ∀ (S : PathElems) ℓ α₀ a τ_p_0 τ_p w, Read new S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      ¬ Ω'.VisiblePath (π ++ S) → Ω.OutsideCurFrame π → α₀ ∉ X → a ∉ X →
      (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) → HasType D Δ (Ξ.killOpt (some a)) ∅ w τ_p) :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  have hout : ∀ ρ : Path, Ω'.OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ := by
    intro ρ
    cases hw with
    | base _ _ hΩ =>
        subst hΩ
        unfold Env.OutsideCurFrame
        rw [Env.curFrame_bindings_length_update]
  intro π_b ℓ a₀ a p₀ p w hx hnv hoc hx₀ hxa haf
  have hoc₀ := (hout π_b).mp hoc
  have hty : ∀ {K : BC.LftCtx} {u u₀ : Value}, (∀ Α, BC.Subtype D Δ.toBC K Α u.toBC u₀.toBC) →
      HasType D Δ K ∅ u₀ p → HasType D Δ K ∅ u p := by
    intro K u u₀ hle h
    unfold HasType at h ⊢
    exact (hle ∅).trans h
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
    obtain rfl := EnvRead.det hv₁ hw.read_written
    have hoc' : Ω.OutsideCurFrame π := hoc₀
    exact hin S ℓ a₀ a p₀ p w hrx hnv hoc' hx₀ hxa haf
  · have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
      fun e S h => hbelow ⟨e :: S, h⟩
    have hnv₀ : ¬ Ω.VisiblePath π_b := fun h => hnv ((hw.visiblePath_iff _ hρ).mpr h)
    rcases EnvWrite.read_cases hw hx with ⟨-, hxo⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
    · exact hO π_b ℓ a₀ a p₀ p w hxo hnv₀ hoc₀ hx₀ hxa haf
    · exact absurd ⟨S, hS⟩ hbelow
    · cases S with
      | nil => exact absurd rfl hSne
      | cons e S =>
          obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
          have hread₀ : Read w₀ S old := by
            obtain ⟨πp, πP⟩ := π
            obtain ⟨bp, bP⟩ := π_b
            have hpos : πp = bp := congrArg Path.pos hS
            have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
            subst hpos hprojs
            obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
            obtain rfl := EnvRead.det hm hy
            obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
            simp only [Value.childAt, Option.some.injEq] at hce
            subst hce
            exact hcs
          have hle : ∀ Α, BC.Subtype D Δ.toBC Ξ Α w.toBC w₀.toBC :=
            hw₀.subtype_back_le hread₀ hsub ((hvw _ _ hy).child (e := .deref) rfl)
          exact hty (fun Α => (hle Α).mono (BC.Ctx.Le.kill_self _ _))
            (hO π_b ℓ a₀ a p₀ p w₀ hy hnv₀ hoc₀ hx₀ hxa haf)

/-- **O1 at the phase exit** gives the outer-view conjunct of FKS v2 there, when the phase context
    is the hidden extension of the exit and the hidden lifetimes are those of the start. -/
theorem Env.OuterViewKillStepsAt.exit {Δ : TyVarCtx} {K : BC.LftCtx} {X : List Lifetime}
    {Ω : Env} (hO : Env.OuterViewKillStepsAt D Δ K Ξ X Ω) (hΞ : Ξ = Env.hctx K Ω)
    (hX : ∀ a, a ∈ Ω.hidden ↔ a ∈ X) :
    ∀ (π_b : Path) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
      Ω.OutsideCurFrame π_b ∧ α₀ ∉ Ω.hidden.toFinset ∧ α ∉ Ω.hidden.toFinset ∧
      (α ∉ K.frozen ∨ α₀ ∉ K.frozen) →
      HasType D Δ ((Env.hctx K Ω).killOpt (some α)) ∅ w τ_p := by
  rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hout, hα₀, hαh, haf⟩
  rw [← hΞ]
  exact hO π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout
    (fun hx => hα₀ (List.mem_toFinset.mpr ((hX α₀).mpr hx)))
    (fun hx => hαh (List.mem_toFinset.mpr ((hX α).mpr hx))) haf

section Lowering

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}

private theorem sameShape_leaf {old new : Value} (hc : ∀ e, new.childAt e = old.childAt e)
    (hv : ∀ e, new.visibleChildAt e = old.visibleChildAt e)
    (hf : ∀ e, new.upToFoldedChildAt e = old.upToFoldedChildAt e)
    (hn : ∀ T n αs τs υs ηs ζ φ, new ≠ .adt T n false αs τs υs ηs ζ φ)
    (ho : ∀ T n αs τs υs ηs ζ φ, old ≠ .adt T n false αs τs υs ηs ζ φ) : old.SameShape new :=
  ⟨hc, hv, hf, fun T n αs τs υs ηs ζ φ => ⟨hn T n αs τs υs ηs ζ φ, ho T n αs τs υs ηs ζ φ⟩⟩

theorem Env.FrozenKillStepsKeep.deadMutBorrow (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hwf : Env.WellFormed D Δ Ξ Ω true) (hΞ : Env.hctx Ξ Ω = Ξ)
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value}
    (hr : EnvRead Ω π (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?))
    (hw : EnvWrite Ω π (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v?) Ω') :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
  cases v? with
  | none =>
      refine hfks.write_lower hr hw
        (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun)
          (fun _ _ _ _ _ _ _ _ => nofun))
        (hw.hidden_mem_iff_of_eq hr rfl) (fun _ => ?_) hwf.variantsWf (by intros; simp_all)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
  | some w =>
      refine hfks.write_lower hr hw
        (sameShape_leaf
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
        (hw.hidden_mem_iff_of_eq hr rfl) (fun _ => ?_) hwf.variantsWf (by intros; simp_all)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)

theorem Env.FrozenKillStepsKeep.deadShrBorrow (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hwf : Env.WellFormed D Δ Ξ Ω true) (hΞ : Env.hctx Ξ Ω = Ξ)
    {α : Option Lifetime} {τ₀ τ : BC.Ty} {v? : Option Value}
    (hr : EnvRead Ω π (.deadShrBorrow α τ₀ τ v?))
    (hw : EnvWrite Ω π (.deadShrBorrow none τ₀ τ v?) Ω') :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
  cases v? with
  | none =>
      refine hfks.write_lower hr hw
        (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun)
          (fun _ _ _ _ _ _ _ _ => nofun))
        (hw.hidden_mem_iff_of_eq hr rfl) (fun _ => ?_) hwf.variantsWf (by intros; simp_all)
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe hv.1) (.reflOld rfl)
  | some w =>
      refine hfks.write_lower hr hw
        (sameShape_leaf
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
        (hw.hidden_mem_iff_of_eq hr rfl) (fun _ => ?_) hwf.variantsWf (by intros; simp_all)
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe hv.1) (.reflOld rfl)

theorem Env.FrozenKillStepsKeep.shrBorrowKeep (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ)) (hd : BC.LftDead Ξ α)
    (hw : EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ none τ) Ω') :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  refine hfks.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (hw.hidden_mem_iff_of_eq hr rfl) (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)

theorem Env.FrozenKillStepsKeep.shrBorrowKill (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hle : BC.LftLe Ξ α (some α₀))
    (hd : BC.LftDead Ξ (some α₀))
    (hw : EnvWrite Ω π (.deadShrBorrow none τ₀ τ none) Ω') :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  refine hfks.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (hw.hidden_mem_iff_of_eq hr rfl) (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .shrBorrow rfl rfl (.deadLe (hd.leDead hle)) (.reflOld rfl)

theorem Env.FrozenKillStepsKeep.shrLoan (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value}
    (hr : EnvRead Ω π (.shrLoan vis ℓ α v))
    (hw : EnvWrite Ω π (.shrLoan vis ℓ none v) Ω') :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  refine hfks.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (hw.hidden_mem_iff_of_eq hr rfl) (fun _ => ?_) hvw (by intros; simp_all)
  cases vis with
  | false => exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      exact .shrLoanOld rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

theorem Env.FrozenKillStepsKeep.fakeMutLoan (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {α : Option Lifetime} {v : Value}
    (hr : EnvRead Ω π (.fakeMutLoan α v))
    (hw : EnvWrite Ω π (.fakeMutLoan none v) Ω') :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  refine hfks.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (hw.hidden_mem_iff_of_eq hr rfl) (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

theorem Env.FrozenKillStepsKeep.cyclicMutBorrowKeep (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hwf : Env.WellFormed D Δ Ξ Ω true) (hΞ : Env.hctx Ξ Ω = Ξ)
    {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hw : EnvWrite Ω π (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v_c) Ω') :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
  refine hfks.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (hw.hidden_mem_iff_of_eq hr rfl) (fun _ => ?_) hwf.variantsWf (by intros; simp_all)
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)

/-- ReorgEnd-PinnedMutableBorrow-Reset: the dead current view of a pinned mutable borrow is reset
    to `∅`, which BC sees as `&β mut` becoming `&∅ mut` with `β` dead. -/
theorem Env.FrozenKillStepsKeep.pinnedMutBorrowReset (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hwf : Env.WellFormed D Δ Ξ Ω true) (hΞ : Env.hctx Ξ Ω = Ξ)
    {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c))
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c v_c) Ω') :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
  refine hfks.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (hw.hidden_mem_iff_of_eq hr rfl) (fun _ => ?_) hwf.variantsWf (by intros; simp_all)
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)

theorem Env.FrozenKillStepsKeep.cyclicMutLoan (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hr : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hw : EnvWrite Ω π (.cyclicMutLoan vis ℓ Α_c none τ_f τs) Ω') :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  refine hfks.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (hw.hidden_mem_iff_of_eq hr rfl) (fun _ => ?_) hvw (by intros; simp_all)
  cases vis with
  | false => exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

theorem Env.FrozenKillStepsKeep.resBorrowKeep (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
    {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty}
    (hr : EnvRead Ω π (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f))
    (hd : BC.LftDead Ξ β)
    (hw : EnvWrite Ω π (.resBorrow res ℓ α₀ α τ_p τs β₀ none τ_f_0 τ_f) Ω') :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  refine hfks.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (hw.hidden_mem_iff_of_eq hr rfl) (fun _ => ?_) hvw (by intros; simp_all)
  cases res with
  | false =>
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | true =>
      simp only [Value.toBC]
      exact .resBorrow (α := some α) (α' := some α) rfl rfl (.reflOld rfl) (.deadLe hd) (.reflOld rfl)
        (.reflOld rfl)

theorem Env.FrozenKillStepsKeep.cyclicResBorrowKeep (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f_0 τ_f τ_p : BC.Ty} {τs : List BC.Ty}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs))
    (hd : BC.LftDead Ξ β)
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ Α_c β₀ none τ_f_0 τ_f τ_p τs) Ω') :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  refine hfks.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (hw.hidden_mem_iff_of_eq hr rfl) (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)

theorem Env.FrozenKillStepsKeep.activatedResBorrow (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_b : Value}
    (hr : EnvRead Ω π (.activatedResBorrow α τ_p β τ_f v_b))
    (hw : EnvWrite Ω π (.activatedResBorrow (Ξ.endLft α) τ_p
      (Ξ.endLft β) τ_f v_b) Ω') :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  refine hfks.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (hw.hidden_mem_iff_of_eq hr rfl) (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .resBorrow rfl rfl (BC.LftEq.endLifetime _ α).2 (BC.LftEq.endLifetime _ β).1
    (.reflOld rfl) (.reflOld rfl)

theorem Env.FrozenKillStepsKeep.resLoanKeep (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs))
    (hd : BC.LftDead Ξ α)
    (hw : EnvWrite Ω π (.resLoan res ℓ α₀ none τ_p v_c vis β₀ β τ_f τs) Ω') :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  refine hfks.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => cases res with | false | true => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => cases res with | false | true => rfl) (fun _ _ _ _ _ _ _ _ => nofun)
      (fun _ _ _ _ _ _ _ _ => nofun))
    (hw.hidden_mem_iff_of_eq hr rfl) (fun _ => ?_) hvw (by intros; simp_all)
  cases res with
  | false =>
      cases vis with | false | true => exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      exact .resLoan rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)

theorem Env.FrozenKillStepsKeep.activatedResLoan (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {v_l : Value}
    (hr : EnvRead Ω π (.activatedResLoan α τ_p τ_c β τ_f v_l))
    (hw : EnvWrite Ω π (.activatedResLoan (Ξ.endLft α) τ_p τ_c
      (Ξ.endLft β) τ_f v_l) Ω') :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  refine hfks.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (hw.hidden_mem_iff_of_eq hr rfl) (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .resLoan rfl rfl (BC.LftEq.endLifetime _ α).1 (BC.LftEq.endLifetime _ β).2
    (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)

/-- ReorgEnd-MutableBorrow-Keep: the tracked borrow written takes the live form from the
    MB-Keep clause. -/
theorem Env.FrozenKillStepsKeep.mutBorrowKeep (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hd : BC.LftDead Ξ α) (hl : BC.LftLive Ξ α₀)
    (hw : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) Ω') :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  refine hfks.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (hw.hidden_mem_iff_of_eq hr rfl)
    (fun _ => by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)) hvw ?_
  intro ℓ' a₀ a p₀ p w hnew hnv hcond hfold
  simp only [Value.mutBorrow.injEq] at hnew
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hnew
  have hnv₀ : ¬ Ω.VisiblePath π :=
    fun h => hnv ((hw.visiblePath_iff π (Path.ne_append_cons π)).mpr h)
  refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
  cases α with
  | none =>
      have hfold₀ : ¬ (∃ η ∈ C α₀, Ω.InsideFoldedHiding π η) ∨
          ((none : Option Lifetime) ≠ none ∧ BC.LftDead Ξ none ∧ BC.LftLive Ξ α₀) := by
        refine .inl fun ⟨η, hη, hi⟩ => ?_
        rcases hfold with h | ⟨h, -⟩
        · exact h ⟨η, hη, (hw.insideFoldedHiding_iff π (Path.ne_append_cons π)).mpr hi⟩
        · exact h rfl
      exact (hfks π _ _ none _ _ _ ⟨hr, hnv₀, hcond, hfold₀⟩).1 (.inl rfl)
  | some a =>
      exact (hfks π _ _ (some a) _ _ _
        ⟨hr, hnv₀, hcond, .inr ⟨Option.some_ne_none a, hd, hl⟩⟩).1 (.inr ⟨hd, hl⟩)

/-! #### O1 twins of the lowering families -/

theorem Env.OuterViewKillStepsAt.deadMutBorrow {X : List Lifetime} (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω)
    (hwf : Env.WellFormed D Δ Ξ Ω true) (hΞ : Env.hctx Ξ Ω = Ξ)
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value}
    (hr : EnvRead Ω π (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?))
    (hw : EnvWrite Ω π (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v?) Ω') :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
  cases v? with
  | none =>
      refine hO.write_lower hr hw
        (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun)
          (fun _ _ _ _ _ _ _ _ => nofun))
        (fun _ => ?_) hwf.variantsWf (by intros; simp_all)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
  | some w =>
      refine hO.write_lower hr hw
        (sameShape_leaf
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
        (fun _ => ?_) hwf.variantsWf (by intros; simp_all)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)

theorem Env.OuterViewKillStepsAt.deadShrBorrow {X : List Lifetime} (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω)
    (hwf : Env.WellFormed D Δ Ξ Ω true) (hΞ : Env.hctx Ξ Ω = Ξ)
    {α : Option Lifetime} {τ₀ τ : BC.Ty} {v? : Option Value}
    (hr : EnvRead Ω π (.deadShrBorrow α τ₀ τ v?))
    (hw : EnvWrite Ω π (.deadShrBorrow none τ₀ τ v?) Ω') :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
  cases v? with
  | none =>
      refine hO.write_lower hr hw
        (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun)
          (fun _ _ _ _ _ _ _ _ => nofun))
        (fun _ => ?_) hwf.variantsWf (by intros; simp_all)
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe hv.1) (.reflOld rfl)
  | some w =>
      refine hO.write_lower hr hw
        (sameShape_leaf
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
        (fun _ => ?_) hwf.variantsWf (by intros; simp_all)
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe hv.1) (.reflOld rfl)

theorem Env.OuterViewKillStepsAt.shrBorrowKeep {X : List Lifetime} (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ)) (hd : BC.LftDead Ξ α)
    (hw : EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ none τ) Ω') :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  refine hO.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)

theorem Env.OuterViewKillStepsAt.shrBorrowKill {X : List Lifetime} (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hle : BC.LftLe Ξ α (some α₀))
    (hd : BC.LftDead Ξ (some α₀))
    (hw : EnvWrite Ω π (.deadShrBorrow none τ₀ τ none) Ω') :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  refine hO.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .shrBorrow rfl rfl (.deadLe (hd.leDead hle)) (.reflOld rfl)

theorem Env.OuterViewKillStepsAt.shrLoan {X : List Lifetime} (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value}
    (hr : EnvRead Ω π (.shrLoan vis ℓ α v))
    (hw : EnvWrite Ω π (.shrLoan vis ℓ none v) Ω') :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  refine hO.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (fun _ => ?_) hvw (by intros; simp_all)
  cases vis with
  | false => exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      exact .shrLoanOld rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

theorem Env.OuterViewKillStepsAt.fakeMutLoan {X : List Lifetime} (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {α : Option Lifetime} {v : Value}
    (hr : EnvRead Ω π (.fakeMutLoan α v))
    (hw : EnvWrite Ω π (.fakeMutLoan none v) Ω') :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  refine hO.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

theorem Env.OuterViewKillStepsAt.cyclicMutBorrowKeep {X : List Lifetime} (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω)
    (hwf : Env.WellFormed D Δ Ξ Ω true) (hΞ : Env.hctx Ξ Ω = Ξ)
    {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hw : EnvWrite Ω π (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v_c) Ω') :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
  refine hO.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (fun _ => ?_) hwf.variantsWf (by intros; simp_all)
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)

theorem Env.OuterViewKillStepsAt.pinnedMutBorrowReset {X : List Lifetime} (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω)
    (hwf : Env.WellFormed D Δ Ξ Ω true) (hΞ : Env.hctx Ξ Ω = Ξ)
    {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c))
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c v_c) Ω') :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
  refine hO.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (fun _ => ?_) hwf.variantsWf (by intros; simp_all)
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)

theorem Env.OuterViewKillStepsAt.cyclicMutLoan {X : List Lifetime} (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hr : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hw : EnvWrite Ω π (.cyclicMutLoan vis ℓ Α_c none τ_f τs) Ω') :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  refine hO.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (fun _ => ?_) hvw (by intros; simp_all)
  cases vis with
  | false => exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

theorem Env.OuterViewKillStepsAt.resBorrowKeep {X : List Lifetime} (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
    {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty}
    (hr : EnvRead Ω π (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f))
    (hd : BC.LftDead Ξ β)
    (hw : EnvWrite Ω π (.resBorrow res ℓ α₀ α τ_p τs β₀ none τ_f_0 τ_f) Ω') :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  refine hO.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (fun _ => ?_) hvw (by intros; simp_all)
  cases res with
  | false =>
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | true =>
      simp only [Value.toBC]
      exact .resBorrow (α := some α) (α' := some α) rfl rfl (.reflOld rfl) (.deadLe hd) (.reflOld rfl)
        (.reflOld rfl)

theorem Env.OuterViewKillStepsAt.cyclicResBorrowKeep {X : List Lifetime} (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f_0 τ_f τ_p : BC.Ty} {τs : List BC.Ty}
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs))
    (hd : BC.LftDead Ξ β)
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ Α_c β₀ none τ_f_0 τ_f τ_p τs) Ω') :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  refine hO.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)

theorem Env.OuterViewKillStepsAt.activatedResBorrow {X : List Lifetime} (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_b : Value}
    (hr : EnvRead Ω π (.activatedResBorrow α τ_p β τ_f v_b))
    (hw : EnvWrite Ω π (.activatedResBorrow (Ξ.endLft α) τ_p
      (Ξ.endLft β) τ_f v_b) Ω') :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  refine hO.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .resBorrow rfl rfl (BC.LftEq.endLifetime _ α).2 (BC.LftEq.endLifetime _ β).1
    (.reflOld rfl) (.reflOld rfl)

theorem Env.OuterViewKillStepsAt.resLoanKeep {X : List Lifetime} (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs))
    (hd : BC.LftDead Ξ α)
    (hw : EnvWrite Ω π (.resLoan res ℓ α₀ none τ_p v_c vis β₀ β τ_f τs) Ω') :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  refine hO.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => cases res with | false | true => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => cases res with | false | true => rfl) (fun _ _ _ _ _ _ _ _ => nofun)
      (fun _ _ _ _ _ _ _ _ => nofun))
    (fun _ => ?_) hvw (by intros; simp_all)
  cases res with
  | false =>
      cases vis with | false | true => exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      exact .resLoan rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)

theorem Env.OuterViewKillStepsAt.activatedResLoan {X : List Lifetime} (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {v_l : Value}
    (hr : EnvRead Ω π (.activatedResLoan α τ_p τ_c β τ_f v_l))
    (hw : EnvWrite Ω π (.activatedResLoan (Ξ.endLft α) τ_p τ_c
      (Ξ.endLft β) τ_f v_l) Ω') :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  refine hO.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (fun _ => ?_) hvw (by intros; simp_all)
  simp only [Value.toBC]
  exact .resLoan rfl rfl (BC.LftEq.endLifetime _ α).1 (BC.LftEq.endLifetime _ β).2
    (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)

/-- ReorgEnd-MutableBorrow-Keep for O1: the written borrow's view becomes `∅`, so it leaves the
    class. -/
theorem Env.OuterViewKillStepsAt.mutBorrowKeep {X : List Lifetime}
    (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω) (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hd : BC.LftDead Ξ α)
    (hw : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) Ω') :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' :=
  hO.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
    (fun _ => by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)) hvw
    (by intros; simp_all)

/-- **O1 across MutableBorrow-Kill** (round 32, the first moving constructor of `hmove`,
    `reports/bc3-inv-walk2.md` §4.2): the borrow becomes a dead borrow at a dead view (its BC view
    lowers: `&∅ mut ≤ &α mut`, `α ≤ α₀` dead; no mutable borrow below it), then the given-back
    value is written at the loan, whose BC view is the loan's own image up to the dead current
    lifetime (`subtypedValSequence.toBC_latest`; a hidden loan gets the bare value, BC view equal).
    K1–K3 follow (`Env.OuterViewKillStepsAt.write_giveBack`); K4, the landed borrows, is `hland`
    (`Env.giveBack_landedKillForm` for a loan reached through BC-transparent nodes). -/
theorem Env.OuterViewKillStepsAt.mutBorrowKill {X : List Lifetime}
    (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω) (hwf : Env.WellFormed D Δ Ξ Ω true)
    (hΞ : Env.hctx Ξ Ω = Ξ) {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_f : Value} {Ω₁ : Env} {Α_l : BC.LftSet} {Λ : Finset LoanId}
    (hrb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hrl : EnvRead Ω π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs)) (hdisj : Path.Disjoint π_b π_l)
    (hα₀ : BC.LftDead Ξ (some α₀))
    (hα' : (BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none))
    (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC none) Ω₁)
    (hseq : subtypedValSequence D Δ Ξ Α_l Λ v_c (τ_f :: τs) v_f)
    (hw₂ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω')
    (hland : ∀ (S : PathElems) ℓ' β₀ a σ_0 σ w, Read (if vis_l then .fakeMutLoan α'_l v_f else v_f)
      S (.mutBorrow ℓ' β₀ (some a) σ_0 σ w) → ¬ Ω'.VisiblePath (π_l ++ S) →
      Ω₁.OutsideCurFrame π_l → β₀ ∉ X → a ∉ X → (a ∉ Γ.frozen ∨ β₀ ∉ Γ.frozen) →
      HasType D Δ (Ξ.killOpt (some a)) ∅ w σ) :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  have hle : BC.LftLe Ξ α (some α₀) := by
    obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
    exact hv.1
  have hαd : BC.LftDead Ξ α := hα₀.leDead hle
  have hO₁ : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω₁ := by
    refine hO.write_giveBack hrb hw₁ (fun _ => ?_) hwf.variantsWf ?_
    · simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hαd) (.reflOld rfl) (.reflOld rfl)
    · intro S ℓ' β₀ a σ_0 σ w hrS
      exfalso
      cases S with
      | nil => cases Read.det hrS (.base rfl rfl)
      | cons e S =>
          obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrS
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  have hrl₁ : EnvRead Ω₁ π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := (hw₁.read_disjoint hdisj).mpr hrl
  have hto := subtypedValSequence.toBC_latest hseq
  have hvw₁ : Env.VariantsWf D Δ Ω₁ := hw₁.variantsWf hwf.variantsWf (.of_leaf
    (fun _ _ _ _ _ => nofun)
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
  refine hO₁.write_giveBack hrl₁ hw₂ (fun _ => ?_) hvw₁ hland
  cases vis_l with
  | true =>
      simp only [if_true, Value.toBC, hto]
      rcases hα' with ⟨-, rfl⟩ | ⟨hd, rfl⟩
      · exact .reflOld rfl
      · exact .mutLoan (α := none) (β := some α_l) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | false =>
      simp only [Bool.false_eq_true, if_false, Value.toBC, hto]
      exact .reflOld rfl

end Lowering

/-! ### The batch of hard shared borrows -/

/-- A shared borrow after a step of the batch was there before it: the batch only replaces shared
    borrows, which have no children, by dead shared borrows. -/
theorem DirectShrEnvEnd.shrBorrow_read_back {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (h : DirectShrEnvEnd Ξ Ω Ω') {ρ : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty}
    {α : Option Lifetime} {τ : BC.Ty} (hr : EnvRead Ω' ρ (.shrBorrow ℓ α₀ τ₀ α τ)) :
    EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) := by
  cases h with
  | kill _ _ hw =>
      rcases EnvWrite.read_cases hw hr with ⟨-, h⟩ | ⟨S, -, hS⟩ | ⟨S, -, hSne, old, -, hW⟩
      · exact h
      · cases S with
        | nil => cases Read.det hS (.base rfl rfl)
        | cons e S =>
            obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hS
            cases e with
            | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      · cases hW with
        | base hP => exact absurd hP hSne
        | _ => simp_all

theorem ShrEnvEnd.shrBorrow_read_back {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (h : ShrEnvEnd Ξ Ω Ω') {ρ : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty}
    {α : Option Lifetime} {τ : BC.Ty} (hr : EnvRead Ω' ρ (.shrBorrow ℓ α₀ τ₀ α τ)) :
    EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) := by
  induction h with
  | refl => exact hr
  | tail _ hlast ih => exact ih (hlast.shrBorrow_read_back hr)

/-- The batch of hard shared borrows keeps `Env.VariantsWf` (it writes childless dead borrows). -/
theorem ShrEnvEnd.variantsWf {Δ : TyVarCtx} {Ω Ω' : Env} (hsteps : ShrEnvEnd Ξ Ω Ω')
    (hvw : Env.VariantsWf D Δ Ω) : Env.VariantsWf D Δ Ω' := by
  induction hsteps with
  | refl => exact hvw
  | tail _ hlast ih =>
      cases hlast with
      | kill _ _ hw =>
          exact hw.variantsWf ih (.of_leaf (fun _ _ _ _ _ => nofun)
            (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl))

/-- **The batch of hard shared borrows keeps `frozen_kill_steps` with the MB-Keep clause**: each
    step is ReorgEnd-SharedBorrow-Kill on a shared borrow of the source, whose current lifetime is
    below its initial one. -/
theorem Env.FrozenKillStepsKeep.shrEnvEnd {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hsteps : ShrEnvEnd Ξ Ω Ω') (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hvw : Env.VariantsWf D Δ Ω) (hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe Ξ α (some α₀)) :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' ∧ ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := by
  induction hsteps with
  | refl => exact ⟨hfks, fun _ => Iff.rfl⟩
  | @tail b c hprefix hlast ih =>
      obtain ⟨hf, hh⟩ := ih
      cases hlast with
      | kill hr hd hw =>
          have hle := hsb _ _ _ _ _ _ (ShrEnvEnd.shrBorrow_read_back hprefix hr)
          exact ⟨hf.shrBorrowKill (ShrEnvEnd.variantsWf hprefix hvw) hr hle hd hw,
            fun a => (hw.hidden_mem_iff_of_eq hr rfl a).trans (hh a)⟩

/-- O1 across the batch of hard shared borrows. -/
theorem Env.OuterViewKillStepsAt.shrEnvEnd {Δ : TyVarCtx} {Γ : BC.LftCtx} {X : List Lifetime}
    {Ω Ω' : Env} (hsteps : ShrEnvEnd Ξ Ω Ω') (hO : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω)
    (hvw : Env.VariantsWf D Δ Ω) (hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe Ξ α (some α₀)) :
    Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  induction hsteps with
  | refl => exact hO
  | @tail b c hprefix hlast ih =>
      cases hlast with
      | kill hr hd hw =>
          have hle := hsb _ _ _ _ _ _ (ShrEnvEnd.shrBorrow_read_back hprefix hr)
          exact ih.shrBorrowKill (ShrEnvEnd.variantsWf hprefix hvw) hr hle hd hw

/-- O1 across an enlargement of the cyclic sets. -/
theorem Env.OuterViewKillStepsAt.of_cyclicSetsEq {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} {Ω Ω' : Env} (h : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω)
    (heq : Env.CyclicSetsEq Ω Ω') : Env.OuterViewKillStepsAt D Δ Γ Ξ X Ω' := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hx hxa haf
  obtain ⟨v, hv, he⟩ := EnvRead.cyclicSetsEq hr heq.symm
  simp only [Value.eraseCyclicSets] at he
  obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
  exact (h π_b ℓ α₀ a τ_p_0 τ_p u hv (fun hvis => hnv ((heq.visiblePath_iff π_b).mp hvis))
    ((heq.outsideCurFrame_iff π_b).mpr hout) hx hxa haf).of_eraseCyclicSets hu.symm

/-! ### Writes with given clauses below the written path (give-backs)

A give-back is two writes; in between, the moved content is in neither place, so the hidden list
of the environment shrinks. The clauses are therefore stated against a fixed list `X` of hidden
lifetimes (`Env.FrozenKillStepsKeepX`; `Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω` is the instance
`X = Ω.hidden`). -/

theorem Env.FrozenKillStepsKeep.toX {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω) : Env.FrozenKillStepsKeepX D Δ Γ Ξ P C Ω.hidden Ω := h

theorem Env.FrozenKillStepsKeepX.ofX {Δ : TyVarCtx} {Γ : BC.LftCtx} {X : List Lifetime}
    {Ω : Env} (h : Env.FrozenKillStepsKeepX D Δ Γ Ξ P C X Ω) (hX : ∀ a, a ∈ Ω.hidden ↔ a ∈ X) :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold⟩
  exact h π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, Env.frozenKillCondK_congr hX id hcond, hfold⟩

/-- **`frozen_kill_steps` (with the MB-Keep clause) across a write whose BC view lowers**, given
    the clauses at and below the written path: above it the contents of the mutable borrows lower
    (`Write.subtype_back_le`), elsewhere nothing changes. -/
theorem Env.FrozenKillStepsKeepX.write_le_below {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} {Ω Ω' : Env}
    (hfks : Env.FrozenKillStepsKeepX D Δ Γ Ξ P C X Ω) {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hvw : Env.VariantsWf D Δ Ω)
    (hin : Env.FrozenKillStepsKeepBelow D Δ Γ Ξ P C X Ω' π) :
    Env.FrozenKillStepsKeepX D Δ Γ Ξ P C X Ω' := by
  have hout : ∀ ρ : Path, Ω'.OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ := by
    intro ρ
    cases hw with
    | base _ _ hΩ =>
        subst hΩ
        unfold Env.OutsideCurFrame
        rw [Env.curFrame_bindings_length_update]
  rintro π_b ℓ a₀ a p₀ p w ⟨hx, hnv, hcond, hfold⟩
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    exact hin S ℓ a₀ a p₀ p w ⟨hx, hnv, hcond, hfold⟩
  have hcond₀ : a₀ ∈ X.toFinset \ P ∨ (Ω.OutsideCurFrame π_b ∧ a₀ ∉ Γ.frozen ∪ X.toFinset) :=
    hcond.imp_right fun h => ⟨(hout _).mp h.1, h.2⟩
  have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
    fun e S h => hbelow ⟨e :: S, h⟩
  have hnv₀ : ¬ Ω.VisiblePath π_b := fun h => hnv ((hw.visiblePath_iff _ hρ).mpr h)
  have hfold₀ : ¬ (∃ η ∈ C a₀, Ω.InsideFoldedHiding π_b η) ∨
      (a ≠ none ∧ BC.LftDead Ξ a ∧ BC.LftLive Ξ a₀) :=
    hfold.imp_left ( fun hn ⟨η, hη, hi⟩ =>
      hn ⟨η, hη, (hw.insideFoldedHiding_iff _ hρ).mpr hi⟩)
  have hnh : a = none ∨ (BC.LftDead Ξ a ∧ BC.LftLive Ξ a₀) →
      a = none ∨ (BC.LftDead Ξ a ∧ BC.LftLive Ξ a₀) := id
  have hty : ∀ {K : BC.LftCtx} {u u₀ : Value}, (∀ Α, BC.Subtype D Δ.toBC K Α u.toBC u₀.toBC) →
      HasType D Δ K ∅ u₀ p → HasType D Δ K ∅ u p := by
    intro K u u₀ hle h
    unfold HasType at h ⊢
    exact (hle ∅).trans h
  rcases EnvWrite.read_cases hw hx with ⟨-, hx₀⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
  · exact (hfks π_b ℓ a₀ a p₀ p w ⟨hx₀, hnv₀, hcond₀, hfold₀⟩).imp
      (fun h hα => h (hnh hα)) id
  · exact absurd ⟨S, hS⟩ hbelow
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e S =>
        obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
        have hread₀ : Read w₀ S old := by
          obtain ⟨πp, πP⟩ := π
          obtain ⟨bp, bP⟩ := π_b
          have hpos : πp = bp := congrArg Path.pos hS
          have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
          subst hpos hprojs
          obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
          obtain rfl := EnvRead.det hm hy
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
          simp only [Value.childAt, Option.some.injEq] at hce
          subst hce
          exact hcs
        have hle : ∀ Α, BC.Subtype D Δ.toBC Ξ Α w.toBC w₀.toBC :=
          hw₀.subtype_back_le hread₀ hsub ((hvw _ _ hy).child (e := .deref) rfl)
        obtain ⟨hn₀, hs₀⟩ := hfks π_b ℓ a₀ a p₀ p w₀ ⟨hy, hnv₀, hcond₀, hfold₀⟩
        exact ⟨fun ha => hty hle (hn₀ (hnh ha)), fun ha => hty
          (fun Α => (hle Α).mono (BC.Ctx.Le.kill_self _ _)) (hs₀ ha)⟩

/-- A write of a childless node that is not a mutable borrow, whose BC view lowers. -/
theorem Env.FrozenKillStepsKeepX.write_childless {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} {Ω Ω' : Env}
    (hfks : Env.FrozenKillStepsKeepX D Δ Γ Ξ P C X Ω) {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hvw : Env.VariantsWf D Δ Ω)
    (hleaf : ∀ e, new.childAt e = none)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.FrozenKillStepsKeepX D Δ Γ Ξ P C X Ω' := by
  refine hfks.write_le_below hr hw hsub hvw ?_
  rintro S ℓ α₀ α τ_p_0 τ_p w ⟨hx, -⟩
  obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
  obtain rfl := EnvRead.det hv₁ hw.read_written
  cases S with
  | nil => exact absurd (Read.det hrx (.base rfl rfl)).symm (hnmb _ _ _ _ _ _)
  | cons e S =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrx
      rw [hleaf e] at hc
      cases hc

/-- **The two writes of ReorgEnd-MutableBorrow-Kill** (`reports/bc3-assess-fks-phase.md` §1.3):
    the borrow side (the killed borrow becomes a childless dead borrow; its BC view lowers since
    its current lifetime is below its dead initial one) and the loan side (the loan's BC view is
    `latest(τ_f, τ_s)`, the moved content's) keep `frozen_kill_steps` everywhere but at the
    borrows of the moved content, whose clauses are the premise `hin`. -/
theorem Env.FrozenKillStepsKeep.mutBorrowKill_of_below {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hwf : Env.WellFormed D Δ Ξ Ω true) (hΞ : Env.hctx Ξ Ω = Ξ)
    {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c v_f : Value}
    {Α_l : BC.LftSet} {Λ : Finset LoanId}
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hl : EnvRead Ω π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs)) (hdisj : Path.Disjoint π_b π_l)
    (hα₀ : BC.LftDead Ξ (some α₀))
    (hsplit : α'_l = some α_l ∨ α'_l = none)
    (hw₀ : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC none) Ω₁)
    (hseq : subtypedValSequence D Δ Ξ Α_l Λ v_c (τ_f :: τs) v_f)
    (hw₁ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω')
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hin : Env.FrozenKillStepsKeepBelow D Δ Γ Ξ P C Ω.hidden Ω' π_l) :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hb
  have hf₁ : Env.FrozenKillStepsKeepX D Δ Γ Ξ P C Ω.hidden Ω₁ :=
    hfks.toX.write_childless hb hw₀ (fun _ => by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (.reflOld rfl))
      hwf.variantsWf (fun e => by
        cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ => nofun)
  have hl₁ : EnvRead Ω₁ π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := (hw₀.read_disjoint hdisj).mpr hl
  have hvw₁ : Env.VariantsWf D Δ Ω₁ := hw₀.variantsWf hwf.variantsWf (.of_leaf
    (fun _ _ _ _ _ => nofun)
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
  have hto := hseq.toBC_latest
  refine (hf₁.write_le_below hl₁ hw₁ (fun _ => ?_) hvw₁ hin).ofX hhid
  cases vis_l with
  | false => exact .reflOld (by simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto])
  | true =>
      simp only [↓reduceIte, Value.toBC, hto]
      rcases hsplit with rfl | rfl
      · exact .mutLoan (α := some α_l) (β := some α_l) rfl rfl (.reflOld rfl) (.reflOld rfl)
      · exact .mutLoan (α := none) (β := some α_l) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

/-- ReorgEnd-PinnedMutableBorrow-Kill, as `mutBorrowKill_of_below`: the pinned borrow becomes a
    dead borrow with the same BC view. -/
theorem Env.FrozenKillStepsKeep.pinnedMutBorrowKill_of_below {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hwf : Env.WellFormed D Δ Ξ Ω true) (hΞ : Env.hctx Ξ Ω = Ξ)
    {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {β_c : Option Lifetime} {α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c τ_f : BC.Ty} {τs : List BC.Ty} {v_c v_f : Value}
    {Α_l : BC.LftSet} {Λ : Finset LoanId}
    (hb : EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c))
    (hl : EnvRead Ω π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs)) (hdisj : Path.Disjoint π_b π_l)
    (hsplit : α'_l = some α_l ∨ α'_l = none)
    (hw₀ : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c none) Ω₁)
    (hseq : subtypedValSequence D Δ Ξ Α_l Λ v_c (τ_f :: τs) v_f)
    (hw₁ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω')
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hin : Env.FrozenKillStepsKeepBelow D Δ Γ Ξ P C Ω.hidden Ω' π_l) :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hb
  have hf₁ : Env.FrozenKillStepsKeepX D Δ Γ Ξ P C Ω.hidden Ω₁ :=
    hfks.toX.write_childless hb hw₀ (fun _ => by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl))
      hwf.variantsWf (fun e => by
        cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ => nofun)
  have hl₁ : EnvRead Ω₁ π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := (hw₀.read_disjoint hdisj).mpr hl
  have hvw₁ : Env.VariantsWf D Δ Ω₁ := hw₀.variantsWf hwf.variantsWf (.of_leaf
    (fun _ _ _ _ _ => nofun)
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
  have hto := hseq.toBC_latest
  refine (hf₁.write_le_below hl₁ hw₁ (fun _ => ?_) hvw₁ hin).ofX hhid
  cases vis_l with
  | false => exact .reflOld (by simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto])
  | true =>
      simp only [↓reduceIte, Value.toBC, hto]
      rcases hsplit with rfl | rfl
      · exact .mutLoan (α := some α_l) (β := some α_l) rfl rfl (.reflOld rfl) (.reflOld rfl)
      · exact .mutLoan (α := none) (β := some α_l) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

/-- ReorgEnd-CyclicMutableBorrow, as `mutBorrowKill_of_below`: the cyclic borrow (dead, so its
    stored current lifetime is dead) becomes a dead borrow, the cyclic loan the moved content. -/
theorem Env.FrozenKillStepsKeep.cyclicMutBorrow_of_below {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hwf : Env.WellFormed D Δ Ξ Ω true) (hΞ : Env.hctx Ξ Ω = Ξ)
    {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α_l β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty} {v_c v_f : Value}
    {Α_l : BC.LftSet} {Λ : Finset LoanId}
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs)) (hdisj : Path.Disjoint π_b π_l)
    (hw₀ : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hseq : subtypedValSequence D Δ Ξ Α_l Λ v_c (τ_f :: τs) v_f)
    (hw₁ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) Ω')
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hin : Env.FrozenKillStepsKeepBelow D Δ Γ Ξ P C Ω.hidden Ω' π_l) :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hb
  have hf₁ : Env.FrozenKillStepsKeepX D Δ Γ Ξ P C Ω.hidden Ω₁ :=
    hfks.toX.write_childless hb hw₀ (fun _ => by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl))
      hwf.variantsWf (fun e => by
        cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ => nofun)
  have hl₁ : EnvRead Ω₁ π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs) :=
    (hw₀.read_disjoint hdisj).mpr hl
  have hvw₁ : Env.VariantsWf D Δ Ω₁ := hw₀.variantsWf hwf.variantsWf (.of_leaf
    (fun _ _ _ _ _ => nofun)
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
  have hto := hseq.toBC_latest
  refine (hf₁.write_le_below hl₁ hw₁ (fun _ => ?_) hvw₁ hin).ofX hhid
  cases vis_l with
  | false => exact .reflOld (by simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto])
  | true => exact .reflOld (by simp only [↓reduceIte, Value.toBC, hto])

/-- ReorgEnd-VirtualMutableLoan, as `mutBorrowKill_of_below` with the loan side only. -/
theorem Env.FrozenKillStepsKeep.virtualMutLoan_of_below {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    {π_l : Path} {α₀ α : Lifetime} {α' : Option Lifetime} {v v_f : Value}
    {τ_f : BC.Ty} {τs : List BC.Ty} {Α_l : BC.LftSet} {Λ : Finset LoanId}
    (hvw : Env.VariantsWf D Δ Ω) (hl : EnvRead Ω π_l (.virtualMutLoan α₀ α v τ_f τs))
    (hsplit : α' = some α ∨ α' = none)
    (hseq : subtypedValSequence D Δ Ξ Α_l Λ v (τ_f :: τs) v_f)
    (hw : EnvWrite Ω π_l (.fakeMutLoan α' v_f) Ω')
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hin : Env.FrozenKillStepsKeepBelow D Δ Γ Ξ P C Ω.hidden Ω' π_l) :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  have hto := hseq.toBC_latest
  refine (hfks.toX.write_le_below hl hw (fun _ => ?_) hvw hin).ofX hhid
  simp only [Value.toBC, hto]
  rcases hsplit with rfl | rfl
  · exact .mutLoan (α := some α) (β := some α) rfl rfl (.reflOld rfl) (.reflOld rfl)
  · exact .mutLoan (α := none) (β := some α) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

/-! ### The cyclic conversions and the reserved activations / returns -/

/-- The nodes a moving `ReorgEnd` rule rewrites with the content it moves or hides. -/
def Value.IsMovingSite : Value → Prop
  | .mutLoan .. | .cyclicMutLoan .. | .virtualMutLoan .. | .mutBorrow .. | .pinnedMutBorrow ..
  | .resBorrow .. | .resLoan .. | .cyclicResBorrow .. | .cyclicResLoan .. => True
  | _ => False

/-- A value without mutable borrows. -/
def Value.NoMutBorrow (v : Value) : Prop :=
  ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), ¬ Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)

theorem Value.NoMutBorrow.of_children {y : Value}
    (hy : ∀ ℓ α₀ α τ_p_0 τ_p w, y ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hc : ∀ e c, y.childAt e = some c → c.NoMutBorrow) : y.NoMutBorrow := by
  intro P ℓ α₀ α τ_p_0 τ_p w hr
  cases P with
  | nil => exact hy _ _ _ _ _ _ (Read.det hr (.base rfl rfl)).symm
  | cons e P =>
      obtain ⟨c, hce, hcr⟩ := Read.cons_iff.mp hr
      exact hc e c hce P ℓ α₀ α τ_p_0 τ_p w hcr

theorem Value.NoMutBorrow.mutLoan {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} : (Value.mutLoan vis ℓ α₀ α τ_f τs).NoMutBorrow :=
  .of_children (fun _ _ _ _ _ _ => nofun) (fun e c h => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at h)

theorem Value.NoMutBorrow.fakeMutLoan {α : Option Lifetime} {v : Value} (h : v.NoMutBorrow) :
    (Value.fakeMutLoan α v).NoMutBorrow :=
  .of_children (fun _ _ _ _ _ _ => nofun) (fun e c hc => by
    cases e with
    | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
    | loan => ?_
    simp [Value.childAt] at hc
    subst hc
    exact h)

theorem Value.NoMutBorrow.activatedResLoan {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty}
    {v : Value} (h : v.NoMutBorrow) : (Value.activatedResLoan α τ_p τ_c β τ_f v).NoMutBorrow :=
  .of_children (fun _ _ _ _ _ _ => nofun) (fun e c hc => by
    cases e with
    | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
    | loan => ?_
    simp [Value.childAt] at hc
    subst hc
    exact h)

/-- The clauses below a path whose written value has no mutable borrow hold vacuously. -/
theorem Env.FrozenKillStepsKeepBelow.of_noMutBorrow {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} {Ω Ω' : Env} {π : Path} {new : Value} (hw : EnvWrite Ω π new Ω')
    (hno : new.NoMutBorrow) : Env.FrozenKillStepsKeepBelow D Δ Γ Ξ P C X Ω' π := by
  rintro S ℓ α₀ α τ_p_0 τ_p w ⟨hx, -⟩
  obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
  obtain rfl := EnvRead.det hv₁ hw.read_written
  exact absurd hrx (hno S ℓ α₀ α τ_p_0 τ_p w)

section Conversions

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}

/-- ReorgEnd-MutableBorrow-Cyclic: the borrow becomes a cyclic borrow whose BC view is lowered
    (its dead current lifetime to `∅`, the loan inside to its cyclic form). -/
theorem Env.FrozenKillStepsKeep.mutBorrowCyclic_of_below (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hwf : Env.WellFormed D Δ Ξ Ω true) (hΞ : Env.hctx Ξ Ω = Ξ)
    {π_b : Path} {π_l : PathElems} {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v'_c : Value}
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hl : EnvRead Ω (π_b ++ (PathElem.deref :: π_l)) (.mutLoan vis_l ℓ α₀ α_l τ_f τs))
    (hα₀ : BC.LftDead Ξ (some α₀))
    (hsplit : α'_l = some α_l ∨ α'_l = none)
    (hwi : Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c)
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) v'_c.toBC v'_c)
      Ω')
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hin : Env.FrozenKillStepsKeepBelow D Δ Γ Ξ P C Ω.hidden Ω' π_b) :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hb
  have hri : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := hb.child_read rfl hl
  have hle := hwi.subtype_back_le (D := D) (Δ := Δ) (Γ := Ξ) hri (fun _ => by
    cases vis_l with
    | false => exact .reflOld (by simp only [Value.toBC])
    | true =>
        simp only [Value.toBC]
        rcases hsplit with rfl | rfl
        · exact .mutLoan (α := some α_l) (β := some α_l) rfl rfl (.reflOld rfl) (.reflOld rfl)
        · exact .mutLoan (α := none) (β := some α_l) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl))
    ((hwf.variantsWf _ _ hb).child (e := .deref) rfl)
  refine (hfks.toX.write_le_below hb hw (fun _ => ?_) hwf.variantsWf hin).ofX hhid
  simp only [Value.toBC]
  exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (hle _)

/-- ReorgEnd-PinnedMutableBorrow-Cyclic: the cyclic borrow keeps the pinned borrow's BC view. -/
theorem Env.FrozenKillStepsKeep.pinnedMutBorrowCyclic_of_below
    (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hwf : Env.WellFormed D Δ Ξ Ω true) (hΞ : Env.hctx Ξ Ω = Ξ)
    {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {v_c v'_c : Value}
    (hb : EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c))
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) τ_c v'_c) Ω')
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hin : Env.FrozenKillStepsKeepBelow D Δ Γ Ξ P C Ω.hidden Ω' π_b) :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hb
  exact (hfks.toX.write_le_below hb hw (fun _ => by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl))
    hwf.variantsWf hin).ofX hhid

/-- ReorgEnd-ReservedBorrow-Activate: the reserved loan's BC view is kept by its activated /
    mutable form, which holds no mutable borrow, and the reserved borrow's by its activated /
    mutable form, whose content is the moved one. -/
theorem Env.FrozenKillStepsKeep.resBorrowActivate_of_below (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hvw : Env.VariantsWf D Δ Ω) {Ω₁ : Env} {π_l π_b : Path} {res_l res_b vis : Bool} {ℓ : LoanId}
    {α₀ α_b β₀ : Lifetime} {α_l β_b β_l : Option Lifetime}
    {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
    {v_c v_p : Value} {Α_b : BC.LftSet} {Λ : Finset LoanId}
    (hl : EnvRead Ω π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l))
    (hb : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hseq : subtypedValSequence D Δ Ξ Α_b Λ v_c (τ_p_b :: τ_s_b) v_p)
    (hw₀ : EnvWrite Ω π_l (if res_l then
        .activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)) Ω₁)
    (hw₁ : EnvWrite Ω₁ π_b (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
      else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) Ω')
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hin : Env.FrozenKillStepsKeepBelow D Δ Γ Ξ P C Ω.hidden Ω' π_b) :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  have hto := hseq.toBC_latest
  have hnoML : ∀ v : Value, v = (if vis && β_l.isNone then
      .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l) → v.NoMutBorrow := by
    intro v hv
    subst hv
    split
    · exact Value.NoMutBorrow.mutLoan.fakeMutLoan
    · exact Value.NoMutBorrow.mutLoan
  have hvML : ∀ v : Value, v = (if vis && β_l.isNone then
      .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l) →
      v.VariantsWf D Δ.toBC := by
    intro v hv
    subst hv
    split
    · exact Value.VariantsWf.mutLoan.fakeMutLoan
    · exact Value.VariantsWf.mutLoan
  have hvw₁ : Env.VariantsWf D Δ Ω₁ := by
    refine hw₀.variantsWf hvw ?_
    cases res_l
    · exact hvML _ (by simp)
    · exact (hvML _ rfl).activatedResLoan
  have hf₁ : Env.FrozenKillStepsKeepX D Δ Γ Ξ P C Ω.hidden Ω₁ := by
    refine hfks.toX.write_le_below hl hw₀ (fun _ => .reflOld ?_) hvw (.of_noMutBorrow hw₀ ?_)
    · cases res_l with
      | false | true =>
          cases vis with | false | true => cases β_l with | none | some => simp [Value.toBC]
    · cases res_l
      · exact hnoML _ (by simp)
      · exact (hnoML _ rfl).activatedResLoan
  have hb₁ := (hw₀.read_disjoint hdisj).mpr hb
  refine (hf₁.write_le_below hb₁ hw₁ (fun _ => .reflOld ?_) hvw₁ hin).ofX hhid
  cases res_b with | false | true => simp [Value.toBC, hto]

/-- ReorgEnd-ReservedBorrow-Cyclic: the reserved loan becomes a cyclic reserved loan (activated
    if reserved) whose content is the old one with the reserved borrow made cyclic; the BC view is
    kept. -/
theorem Env.FrozenKillStepsKeep.resBorrowCyclic_of_below (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hvw : Env.VariantsWf D Δ Ω) {π_l : Path} {Pi_b : PathElems} {res_l res_b vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ α_b β₀ : Lifetime} {α_l β_b β_l : Option Lifetime}
    {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty} {v_c v'_c : Value}
    (hl : EnvRead Ω π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l))
    (hrb : Read v_c Pi_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b))
    (hwi : Write v_c Pi_b (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
      else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b) v'_c)
    (hw : EnvWrite Ω π_l (if res_l then
        .activatedResLoan α_l τ_p_l v'_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l
              τ_s_l v'_c)
          else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l
              τ_s_l v'_c)
          else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)) Ω')
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hin : Env.FrozenKillStepsKeepBelow D Δ Γ Ξ P C Ω.hidden Ω' π_l) :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  have hle := hwi.subtype_back_le (D := D) (Δ := Δ) (Γ := Ξ) hrb
    (fun _ => .reflOld (by cases res_b with | false | true => simp [Value.toBC]))
    ((hvw _ _ hl).child (e := .loan) rfl)
  refine (hfks.toX.write_le_below hl hw (fun Α => ?_) hvw hin).ofX hhid
  cases res_l with
  | true =>
      simp only [↓reduceIte, Value.toBC]
      exact .resLoan rfl rfl (.reflOld rfl) (.reflOld rfl) (.reflOld rfl) (hle _) (.reflOld rfl)
  | false =>
      exact .reflOld (by cases vis with | false | true => cases β_l with | none | some => simp [Value.toBC])

/-- ReorgEnd-CyclicReservedBorrow: the cyclic reserved loan becomes a mutable loan (no mutable
    borrow, same BC view) and the cyclic reserved borrow a mutable borrow of the moved content
    (same BC view). -/
theorem Env.FrozenKillStepsKeep.cyclicResBorrow_of_below (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω)
    (hvw : Env.VariantsWf D Δ Ω) {Ω₁ : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Ty}
    {τs τs' : List BC.Ty} {v_c v_p : Value} {Α_b : BC.LftSet} {Λ : Finset LoanId}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs'))
    (hdisj : Path.Disjoint π_l π_b)
    (hseq : subtypedValSequence D Δ Ξ Α_b Λ v_c (τ_p :: τs') v_p)
    (hw₀ : EnvWrite Ω π_l (.mutLoan vis ℓ β₀ β τ_f τs) Ω₁)
    (hw₁ : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) Ω')
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hin : Env.FrozenKillStepsKeepBelow D Δ Γ Ξ P C Ω.hidden Ω' π_b) :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  have hto := hseq.toBC_latest
  have hf₁ : Env.FrozenKillStepsKeepX D Δ Γ Ξ P C Ω.hidden Ω₁ :=
    hfks.toX.write_le_below hl hw₀ (fun _ => .reflOld (by cases vis with | false | true => simp [Value.toBC]))
      hvw (.of_noMutBorrow hw₀ Value.NoMutBorrow.mutLoan)
  have hb₁ := (hw₀.read_disjoint hdisj).mpr hb
  have hvw₁ : Env.VariantsWf D Δ Ω₁ := hw₀.variantsWf hvw Value.VariantsWf.mutLoan
  exact (hf₁.write_le_below hb₁ hw₁ (fun _ => .reflOld (by simp [Value.toBC, hto])) hvw₁
    hin).ofX hhid

/-- ReorgEnd-CyclicReservedBorrow-MutReturn: the cyclic reserved loan is replaced by the returned
    content, behind a fake loan at the ended lifetime when visible. -/
theorem Env.FrozenKillStepsKeep.cyclicResBorrowMutReturn_of_below
    (hfks : Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω) (hvw : Env.VariantsWf D Δ Ω)
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} {v_c v_p v_f : Value} {Α_l : BC.LftSet}
    {Λ : Finset LoanId}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c))
    (hseq : subtypedValSequence D Δ Ξ Α_l Λ v_p (τ_f :: τs) v_f)
    (hw : EnvWrite Ω π_l (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f
      else v_f) Ω')
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hin : Env.FrozenKillStepsKeepBelow D Δ Γ Ξ P C Ω.hidden Ω' π_l) :
    Env.FrozenKillStepsKeep D Δ Γ Ξ P C Ω' := by
  have hto := hseq.toBC_latest
  refine (hfks.toX.write_le_below hl hw (fun _ => ?_) hvw hin).ofX hhid
  cases vis with
  | false => exact .reflOld (by simp [Value.toBC, hto])
  | true =>
      simp only [↓reduceIte, Value.toBC, hto]
      exact .mutLoan rfl rfl (BC.LftEq.endLifetime _ (some β_l)).2 (.reflOld rfl)

end Conversions

/-! ### Kill-forms of a subject class along the phase (round 53, Route K)

`reports/bc3-inv-subjcover.md` §2.1 (ADOPTED): O1's per-step carry generalized to any subject class
`C` (`Env.ClassKillForms`), for OUT (ii) / RB of `ReorgEnd.tckResidual_open_TODO`. The lowering
writes keep the forms as for O1 (`Env.ClassKillForms.write_lower`); the only written-node
obligation is MutableBorrow-Keep, where a subject of the class at view `∅` comes from the old
borrow's form at its dead view (`hkeep`, `BC.LftCtx.kill_eq_of_dead`). -/

section KillForms

variable {Δ : TyVarCtx} {Ω Ω' : Env} {π : Path} {H : Lifetime → Prop}

/-- Proof-only (round 53; filter `H` m17): **every mutable borrow of the class `C` that is
    non-visible, or whose initial lifetime satisfies `H`, has its kill-form at its view** (O1
    generalized; `C` reads the state, the path, the initial lifetime and the view). The filter `H`
    lets a carry follow members through a visible interval (gap G1, `reports/bc3-atk-g1g2-m16.md`
    §2); `H = ⊥` is the non-visible carry `Env.ClassKillForms`. -/
def Env.ClassKillFormsH (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (H : Lifetime → Prop)
    (C : Env → Path → Lifetime → Option Lifetime → Prop) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → (¬ Ω.VisiblePath π_b ∨ H α₀) →
    C Ω π_b α₀ α → HasType D Δ (Ξ.killOpt α) ∅ w τ_p

/-- Proof-only (m231B): **the class `C` is closed backwards from `Ω'` to `Ω` at every path along
    which the folds hiding a lifetime are kept** (the gate `∀ η, Ω.InsideFoldedHiding ρ η →
    Ω'.InsideFoldedHiding ρ η`). The carry lemmas below use the closure only at such paths and
    supply the gate themselves (`EnvWrite.insideFoldedHiding_iff` off the written path,
    `EnvWrite.insideFoldedHiding_below` below a same-shape write), so a class may read the fold
    exemption on the state (`ReorgEnd.KSClass`, m231B); a class that does not read the state
    ignores the gate. -/
def Env.ClassBackM231 (C : Env → Path → Lifetime → Option Lifetime → Prop) (Ω Ω' : Env) : Prop :=
  ∀ ρ a o, (∀ η, Ω.InsideFoldedHiding ρ η → Ω'.InsideFoldedHiding ρ η) → C Ω' ρ a o → C Ω ρ a o

/-- A closure that ignores the gate (a class read at the phase start). -/
theorem Env.ClassBackM231.of_ungated {C : Env → Path → Lifetime → Option Lifetime → Prop}
    {Ω Ω' : Env} (h : ∀ ρ a o, C Ω' ρ a o → C Ω ρ a o) : Env.ClassBackM231 C Ω Ω' :=
  fun ρ a o _ hc => h ρ a o hc

/-- The fold gate off the written path. -/
theorem EnvWrite.ifhGate_off_m231B {nv : Value} (hw : EnvWrite Ω π nv Ω') {ρ : Path}
    (hρ : ∀ (e : PathElem) (S : PathElems), ρ ≠ π ++ (e :: S)) :
    ∀ η, Ω.InsideFoldedHiding ρ η → Ω'.InsideFoldedHiding ρ η :=
  fun _ h => (hw.insideFoldedHiding_iff ρ hρ).mpr h

/-- The fold gate everywhere along a same-shape write. -/
theorem EnvWrite.ifhGate_same_m231B {old new : Value} (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω') (hs : old.SameShape new) (ρ : Path) :
    ∀ η, Ω.InsideFoldedHiding ρ η → Ω'.InsideFoldedHiding ρ η := by
  intro η h
  by_cases hbelow : ∃ (e : PathElem) (S : PathElems), ρ = π ++ (e :: S)
  · obtain ⟨e, S, rfl⟩ := hbelow
    exact (hw.insideFoldedHiding_below hr hs e S).mpr h
  · exact hw.ifhGate_off_m231B (fun e S h' => hbelow ⟨e, S, h'⟩) η h

/-- A fold read along `Env.CyclicSetsEq` reads a fold with the same metadata (copy of the private
    `Env.CyclicSetsEq.read_adt` of `EnlargePreserve.lean`). -/
theorem Env.CyclicSetsEq.read_adt_m231B {Ω Ω' : Env} (heq : Env.CyclicSetsEq Ω Ω')
    {π : Path} {T : String} {n : Nat} {cons : Bool} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hr : EnvRead Ω π (.adt T n cons hdr τs vs ηs ζ φ)) :
    ∃ vs', EnvRead Ω' π (.adt T n cons hdr τs vs' ηs ζ φ) := by
  obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hr heq
  cases x with
  | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
      simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := hex
      exact ⟨_, hx⟩
  | bot o τ =>
      cases o with
      | none => simp [Value.eraseCyclicSets] at hex
      | some u₀ => simp [Value.eraseCyclicSets] at hex
  | _ => simp [Value.eraseCyclicSets] at hex

/-- The fold gate along an enlargement of the cyclic sets. -/
theorem Env.CyclicSetsEq.ifhGate_m231B {Ω Ω' : Env} (heq : Env.CyclicSetsEq Ω Ω') (ρ : Path) :
    ∀ η, Ω.InsideFoldedHiding ρ η → Ω'.InsideFoldedHiding ρ η := by
  rintro η ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrQ, hm⟩
  obtain ⟨vs', hx⟩ := heq.read_adt_m231B hrQ
  exact ⟨π_f, e, S, _, _, _, _, _, _, _, _, hpos, hprojs, hx, hm⟩

/-- Proof-only (round 53): **every non-visible mutable borrow of the class `C` has its kill-form at
    its view**: `Env.ClassKillFormsH` with the empty filter. -/
abbrev Env.ClassKillForms (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx)
    (C : Env → Path → Lifetime → Option Lifetime → Prop) (Ω : Env) : Prop :=
  Env.ClassKillFormsH D Δ Ξ (fun _ => False) C Ω

/-- **Kill-forms across a lowering write** (`Env.OuterViewKillStepsAt.write_lower` for any class
    whose membership at the target implies membership at the source, `hC`). -/
theorem Env.ClassKillFormsH.write_lower {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hO : Env.ClassKillFormsH D Δ Ξ H C Ω) {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hs : old.SameShape new)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hvw : Env.VariantsWf D Δ Ω)
    (hC : Env.ClassBackM231 C Ω Ω')
    (hat : ∀ ℓ α₀ α τ_p_0 τ_p w, new = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      (¬ Ω'.VisiblePath π ∨ H α₀) → C Ω' π α₀ α → HasType D Δ (Ξ.killOpt α) ∅ w τ_p) :
    Env.ClassKillFormsH D Δ Ξ H C Ω' := by
  intro π_b ℓ a₀ a p₀ p w hx hnv hc
  have hc₀ := hC _ _ _ (hw.ifhGate_same_m231B hr hs π_b) hc
  have hty : ∀ {K : BC.LftCtx} {u u₀ : Value}, (∀ Α, BC.Subtype D Δ.toBC K Α u.toBC u₀.toBC) →
      HasType D Δ K ∅ u₀ p → HasType D Δ K ∅ u p := by
    intro K u u₀ hle h
    unfold HasType at h ⊢
    exact (hle ∅).trans h
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    cases S with
    | nil =>
        have hπ : π ++ ([] : PathElems) = π := by
          obtain ⟨πp, πP⟩ := π
          change (⟨πp, πP ++ []⟩ : Path) = ⟨πp, πP⟩
          rw [List.append_nil]
        rw [hπ] at hx hnv hc
        have hnew : new = .mutBorrow ℓ a₀ a p₀ p w := EnvRead.det hw.read_written hx
        exact hat ℓ a₀ a p₀ p w hnew hnv hc
    | cons e S =>
        obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
        obtain rfl := EnvRead.det hv₁ hw.read_written
        have hxo : EnvRead Ω (π ++ (e :: S)) (.mutBorrow ℓ a₀ a p₀ p w) :=
          EnvRead.append hr (hs.read.mp hrx)
        have hnv₀ : ¬ Ω.VisiblePath (π ++ (e :: S)) ∨ H a₀ :=
          hnv.imp (fun hn h => hn ((hw.visiblePath_below hr hs e S).mpr h)) id
        exact hO _ ℓ a₀ a p₀ p w hxo hnv₀ hc₀
  · have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
      fun e S h => hbelow ⟨e :: S, h⟩
    have hnv₀ : ¬ Ω.VisiblePath π_b ∨ H a₀ :=
      hnv.imp (fun hn h => hn ((hw.visiblePath_iff _ hρ).mpr h)) id
    rcases EnvWrite.read_cases hw hx with ⟨-, hxo⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
    · exact hO π_b ℓ a₀ a p₀ p w hxo hnv₀ hc₀
    · exact absurd ⟨S, hS⟩ hbelow
    · cases S with
      | nil => exact absurd rfl hSne
      | cons e S =>
          obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
          have hread₀ : Read w₀ S old := by
            obtain ⟨πp, πP⟩ := π
            obtain ⟨bp, bP⟩ := π_b
            have hpos : πp = bp := congrArg Path.pos hS
            have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
            subst hpos hprojs
            obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
            obtain rfl := EnvRead.det hm hy
            obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
            simp only [Value.childAt, Option.some.injEq] at hce
            subst hce
            exact hcs
          have hle : ∀ Α, BC.Subtype D Δ.toBC Ξ Α w.toBC w₀.toBC :=
            hw₀.subtype_back_le hread₀ hsub ((hvw _ _ hy).child (e := .deref) rfl)
          exact hty (fun Α => (hle Α).mono (BC.Ctx.Le.kill_self _ _))
            (hO π_b ℓ a₀ a p₀ p w₀ hy hnv₀ hc₀)

/-- **Class kill-forms across a give-back write** (`Env.OuterViewKillStepsAt.write_giveBack` for a
    class): above the written path the BC views lower (`hsub`); at and below it every member of
    the written value is given (`hin`). -/
theorem Env.ClassKillFormsH.write_giveBack {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hO : Env.ClassKillFormsH D Δ Ξ H C Ω) {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hvw : Env.VariantsWf D Δ Ω)
    (hC : Env.ClassBackM231 C Ω Ω')
    (hin : ∀ (S : PathElems) ℓ α₀ α τ_p_0 τ_p w, Read new S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (¬ Ω'.VisiblePath (π ++ S) ∨ H α₀) → C Ω' (π ++ S) α₀ α → HasType D Δ (Ξ.killOpt α) ∅ w τ_p) :
    Env.ClassKillFormsH D Δ Ξ H C Ω' := by
  intro π_b ℓ a₀ a p₀ p w hx hnv hc
  have hty : ∀ {K : BC.LftCtx} {u u₀ : Value}, (∀ Α, BC.Subtype D Δ.toBC K Α u.toBC u₀.toBC) →
      HasType D Δ K ∅ u₀ p → HasType D Δ K ∅ u p := by
    intro K u u₀ hle h
    unfold HasType at h ⊢
    exact (hle ∅).trans h
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
    obtain rfl := EnvRead.det hv₁ hw.read_written
    exact hin S ℓ a₀ a p₀ p w hrx hnv hc
  · have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
      fun e S h => hbelow ⟨e :: S, h⟩
    have hc₀ := hC _ _ _ (hw.ifhGate_off_m231B hρ) hc
    have hnv₀ : ¬ Ω.VisiblePath π_b ∨ H a₀ :=
      hnv.imp (fun hn h => hn ((hw.visiblePath_iff _ hρ).mpr h)) id
    rcases EnvWrite.read_cases hw hx with ⟨-, hxo⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
    · exact hO π_b ℓ a₀ a p₀ p w hxo hnv₀ hc₀
    · exact absurd ⟨S, hS⟩ hbelow
    · cases S with
      | nil => exact absurd rfl hSne
      | cons e S =>
          obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
          have hread₀ : Read w₀ S old := by
            obtain ⟨πp, πP⟩ := π
            obtain ⟨bp, bP⟩ := π_b
            have hpos : πp = bp := congrArg Path.pos hS
            have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
            subst hpos hprojs
            obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
            obtain rfl := EnvRead.det hm hy
            obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
            simp only [Value.childAt, Option.some.injEq] at hce
            subst hce
            exact hcs
          have hle : ∀ Α, BC.Subtype D Δ.toBC Ξ Α w.toBC w₀.toBC :=
            hw₀.subtype_back_le hread₀ hsub ((hvw _ _ hy).child (e := .deref) rfl)
          exact hty (fun Α => (hle Α).mono (BC.Ctx.Le.kill_self _ _))
            (hO π_b ℓ a₀ a p₀ p w₀ hy hnv₀ hc₀)

/-- **Kill-forms across a leaf lowering write** (no mutable borrow written). -/
theorem Env.ClassKillFormsH.write_leaf {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hO : Env.ClassKillFormsH D Δ Ξ H C Ω) {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hs : old.SameShape new)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hvw : Env.VariantsWf D Δ Ω)
    (hC : Env.ClassBackM231 C Ω Ω')
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.ClassKillFormsH D Δ Ξ H C Ω' :=
  hO.write_lower hr hw hs hsub hvw hC fun ℓ α₀ α τ_p_0 τ_p w he =>
    absurd he (hnmb ℓ α₀ α τ_p_0 τ_p w)

/-- **MutableBorrow-Keep for a class**: the written borrow keeps its content at view `∅`; when it
    is in the class at the target, the old borrow (at its dead view `α`) was in it at the source
    (`hkeep`), and its form at `α` is the form at `∅` (`kill(Ξ, α) = Ξ`). -/
theorem Env.ClassKillFormsH.mutBorrowKeep {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hO : Env.ClassKillFormsH D Δ Ξ H C Ω) (hvw : Env.VariantsWf D Δ Ω)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) (hd : BC.LftDead Ξ α)
    (hw : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) Ω')
    (hC : Env.ClassBackM231 C Ω Ω')
    (hkeep : (∀ η, Ω.InsideFoldedHiding π η → Ω'.InsideFoldedHiding π η) →
      C Ω' π α₀ none → C Ω π α₀ α) :
    Env.ClassKillFormsH D Δ Ξ H C Ω' := by
  refine hO.write_lower hr hw
    (sameShape_leaf (fun e => by cases e with | _ => rfl) (fun e => by cases e with | _ => rfl)
      (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ _ _ => nofun)
      (fun _ _ _ _ _ _ _ _ => nofun))
    (fun _ => by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)) hvw hC ?_
  intro ℓ' a₀ a p₀ p w he hnv hc
  simp only [Value.mutBorrow.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
  have hnv₀ : ¬ Ω.VisiblePath π ∨ H α₀ := hnv.imp (fun hn h => hn ((hw.visiblePath_iff π
    fun e S h' => by
      obtain ⟨p, P⟩ := π
      have := congrArg Path.projs h'
      simp at this).mpr h)) id
  have h := hO π ℓ α₀ α τ_p_0 τ_p v_c hr hnv₀
    (hkeep (hw.ifhGate_off_m231B (Path.ne_append_cons π)) hc)
  rw [BC.LftCtx.kill_eq_of_dead hd] at h
  exact h

/-- Kill-forms across an enlargement of the cyclic sets. -/
theorem Env.ClassKillFormsH.of_cyclicSetsEq {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (h : Env.ClassKillFormsH D Δ Ξ H C Ω) (heq : Env.CyclicSetsEq Ω Ω')
    (hC : Env.ClassBackM231 C Ω Ω') : Env.ClassKillFormsH D Δ Ξ H C Ω' := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hc
  obtain ⟨v, hv, he⟩ := EnvRead.cyclicSetsEq hr heq.symm
  simp only [Value.eraseCyclicSets] at he
  obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
  exact (h π_b ℓ α₀ a τ_p_0 τ_p u hv (hnv.imp (fun hn hvis => hn ((heq.visiblePath_iff π_b).mp hvis)) id)
    (hC _ _ _ (heq.ifhGate_m231B π_b) hc)).of_eraseCyclicSets hu.symm

/-- A leaf write (same children, no folded value) keeps the shape (public `sameShape_leaf`). -/
theorem Value.SameShape.of_leaf {old new : Value} (hc : ∀ e, new.childAt e = old.childAt e)
    (hv : ∀ e, new.visibleChildAt e = old.visibleChildAt e)
    (hf : ∀ e, new.upToFoldedChildAt e = old.upToFoldedChildAt e)
    (hn : ∀ T n αs τs υs ηs ζ φ, new ≠ .adt T n false αs τs υs ηs ζ φ)
    (ho : ∀ T n αs τs υs ηs ζ φ, old ≠ .adt T n false αs τs υs ηs ζ φ) : old.SameShape new :=
  sameShape_leaf hc hv hf hn ho

end KillForms

end BorrowCheck.LLBCA

end
