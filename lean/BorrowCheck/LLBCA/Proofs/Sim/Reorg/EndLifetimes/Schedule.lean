module

public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HardStep

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Values.hardCount_pos
    {Alpha : Finset Lifetime} {vs : List Value}
    (hpos : 0 < Values.hardCount Alpha vs) :
    ∃ i, ∃ hi : i < vs.length, 0 < vs[i].hardCount Alpha := by
  induction vs with
  | nil => simp [Values.hardCount] at hpos
  | cons head tail ih =>
      simp only [Values.hardCount] at hpos
      by_cases hhead : 0 < head.hardCount Alpha
      · exact ⟨0, by simp, by simpa using hhead⟩
      · have htail : 0 < Values.hardCount Alpha tail := by omega
        obtain ⟨i, hi, hcomponent⟩ := ih htail
        exact ⟨i + 1, by simpa using hi, by
          simpa only [List.getElem_cons_succ] using hcomponent⟩

@[simp] theorem Env.hardCount_eq_zero
    {Alpha : Finset Lifetime} {Ω : Env} :
    Ω.hardCount Alpha = 0 ↔ Ω.AllNoHard Alpha := by
  unfold Env.hardCount Env.AllNoHard
  generalize Ω.bindings = bl
  induction bl with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons,
        Nat.add_eq_zero_iff, List.mem_cons]
      rw [Value.hardCount_eq_zero]
      constructor
      · rintro ⟨hp, hps⟩ q (rfl | hq)
        · exact hp
        · exact (ih.mp hps) q hq
      · intro hall
        exact ⟨hall p (Or.inl rfl),
          ih.mpr (fun q hq => hall q (Or.inr hq))⟩

inductive Value.HardHead
    (Alpha : Finset Lifetime) (target : Value) : Prop where
  | mutLoanFixed :
      target = .mutLoan vis ℓ α₀ α τ_f τs →
      α₀ ∈ Alpha → HardHead Alpha target
  | mutLoanCurrent :
      target = .mutLoan vis ℓ α₀ α τ_f τs →
      α ∈ Alpha → HardHead Alpha target
  | mutBorrow :
      target = .mutBorrow ℓ α₀ α τ_p v →
      α₀ ∈ Alpha → HardHead Alpha target
  | virtualMutLoanFixed :
      target = .virtualMutLoan α₀ α v τ_f τs →
      α₀ ∈ Alpha → HardHead Alpha target
  | virtualMutLoanCurrent :
      target = .virtualMutLoan α₀ α v τ_f τs →
      α ∈ Alpha → HardHead Alpha target
  | shrBorrow :
      target = .shrBorrow ℓ P α₀ τ₀ α τ →
      α₀ ∈ Alpha → HardHead Alpha target
  /-- A cyclic mutable loan carries no initial lifetime, so the only pending
      obligation it can hold is its own current lifetime. -/
  | cyclicMutLoan :
      target = .cyclicMutLoan vis ℓ α τ_f τs →
      BC.LftMem α Alpha → HardHead Alpha target

def Value.HardHead.InnerNoHard
    (Alpha : Finset Lifetime) : Value → Prop
  | .mutBorrow _ _ _ _ v => v.NoHardPending Alpha
  | .virtualMutLoan _ _ v _ _ => v.NoHardPending Alpha
  | _ => True

private theorem Value.hardCount_pos_ready_read
    {Alpha : Finset Lifetime} :
    ∀ {v : Value}, 0 < v.hardCount Alpha →
      ∃ Q r, Read v Q r ∧ r.HardHead Alpha ∧
        Value.HardHead.InnerNoHard Alpha r := by
  intro v hpos
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit =>
        simp [Value.hardCount] at hpos
    | var name inner =>
        simp only [Value.hardCount] at hpos
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf inner) (by
            simp only [Value.var.sizeOf_spec] at hsize
            omega) hpos rfl
        exact ⟨.var :: Q, r, .var rfl rfl hr, hh, hf⟩
    | tuple vs =>
        simp only [Value.hardCount] at hpos
        obtain ⟨i, hi, hcomponent⟩ :=
          Values.hardCount_pos hpos
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) hcomponent rfl
        exact ⟨.field i :: Q, r,
          .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr,
          hh, hf⟩
    | mutLoan vis ℓ α₀ α τ_f τs =>
        simp only [Value.hardCount] at hpos
        by_cases hα₀ : α₀ ∈ Alpha
        · exact ⟨[], _, .base rfl rfl,
            .mutLoanFixed rfl hα₀, trivial⟩
        · have hα : α ∈ Alpha := by
            by_contra hα
            simp [hα₀, hα] at hpos
          exact ⟨[], _, .base rfl rfl,
            .mutLoanCurrent rfl hα, trivial⟩
    | mutBorrow ℓ α₀ α τ_p w =>
        simp only [Value.hardCount] at hpos
        by_cases hw : 0 < w.hardCount Alpha
        · obtain ⟨Q, r, hr, hh, hf⟩ :=
            ih (sizeOf w) (by
              simp at hsize ⊢
              omega) hw rfl
          exact ⟨.deref :: Q, r,
            .derefMutBorrow rfl rfl hr, hh, hf⟩
        · have hw0 : w.hardCount Alpha = 0 :=
            Nat.eq_zero_of_not_pos hw
          have hα₀ : α₀ ∈ Alpha := by
            by_contra hα₀
            simp [hα₀, hw0] at hpos
          exact ⟨[], _, .base rfl rfl,
            .mutBorrow rfl hα₀,
            Value.hardCount_eq_zero.mp hw0⟩
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none =>
            simp [Value.hardCount] at hpos
        | some w =>
            obtain ⟨Q, r, hr, hh, hf⟩ :=
              ih (sizeOf w) (by
                simp at hsize ⊢
                omega) (by simpa [Value.hardCount] using hpos) rfl
            exact ⟨.bot :: Q, r,
              .deadMutBorrow rfl rfl hr, hh, hf⟩
    | cyclicMutLoan vis ℓ α τ_f τs =>
        have hα : BC.LftMem α Alpha := by
          by_contra hα
          simp [Value.hardCount, hα] at hpos
        exact ⟨[], _, .base rfl rfl,
          .cyclicMutLoan rfl hα, trivial⟩
    | cyclicMutBorrow ℓ β τ_p τ_c w =>
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf w) (by
            simp at hsize ⊢
            omega) (by simpa [Value.hardCount] using hpos) rfl
        exact ⟨.cycle :: Q, r,
          .cyclicMutBorrow rfl rfl hr, hh, hf⟩
    | virtualMutLoan α₀ α w τ_f τs =>
        simp only [Value.hardCount] at hpos
        by_cases hw : 0 < w.hardCount Alpha
        · obtain ⟨Q, r, hr, hh, hf⟩ :=
            ih (sizeOf w) (by
              simp at hsize ⊢
              omega) hw rfl
          exact ⟨.loan :: Q, r,
            .virtualMutLoan rfl rfl hr, hh, hf⟩
        · have hw0 : w.hardCount Alpha = 0 :=
            Nat.eq_zero_of_not_pos hw
          by_cases hα₀ : α₀ ∈ Alpha
          · exact ⟨[], _, .base rfl rfl,
              .virtualMutLoanFixed rfl hα₀,
              Value.hardCount_eq_zero.mp hw0⟩
          · have hα : α ∈ Alpha := by
              by_contra hα
              simp [hα₀, hα, hw0] at hpos
            exact ⟨[], _, .base rfl rfl,
              .virtualMutLoanCurrent rfl hα,
              Value.hardCount_eq_zero.mp hw0⟩
    | fakeMutLoan α w =>
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf w) (by
            simp at hsize ⊢
            omega) (by simpa [Value.hardCount] using hpos) rfl
        exact ⟨.loan :: Q, r,
          .fakeMutLoan rfl rfl hr, hh, hf⟩
    | shrLoan vis ℓ α w =>
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf w) (by
            simp at hsize ⊢
            omega) (by simpa [Value.hardCount] using hpos) rfl
        exact ⟨.loan :: Q, r,
          .shrLoan rfl rfl hr, hh, hf⟩
    | shrBorrow ℓ P α₀ τ₀ α τ =>
        have hα₀ : α₀ ∈ Alpha := by
          by_contra hα₀
          simp [Value.hardCount, hα₀] at hpos
        exact ⟨[], _, .base rfl rfl,
          .shrBorrow rfl hα₀, trivial⟩
    | deadShrBorrow α τ inner =>
        cases inner with
        | none =>
            simp [Value.hardCount] at hpos
        | some w =>
            obtain ⟨Q, r, hr, hh, hf⟩ :=
              ih (sizeOf w) (by
                simp at hsize ⊢
                omega) (by simpa [Value.hardCount] using hpos) rfl
            exact ⟨.bot :: Q, r,
              .deadShrBorrow rfl rfl hr, hh, hf⟩
    | box w =>
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf w) (by
            simp at hsize ⊢
            omega) (by simpa [Value.hardCount] using hpos) rfl
        exact ⟨.deref :: Q, r,
          .derefBox rfl rfl hr, hh, hf⟩
    | bot inner τ =>
        cases inner with
        | none =>
            simp [Value.hardCount] at hpos
        | some w =>
            obtain ⟨Q, r, hr, hh, hf⟩ :=
              ih (sizeOf w) (by
                simp at hsize ⊢
                omega) (by simpa [Value.hardCount] using hpos) rfl
            exact ⟨.bot :: Q, r,
              .bot rfl rfl hr, hh, hf⟩
    | adt T n? cons αs τs vs =>
        simp only [Value.hardCount] at hpos
        obtain ⟨i, hi, hcomponent⟩ :=
          Values.hardCount_pos hpos
        obtain ⟨Q, r, hr, hh, hf⟩ :=
          ih (sizeOf vs[i]) (by
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp at hsize
            omega) hcomponent rfl
        exact ⟨.field i :: Q, r,
          .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr,
          hh, hf⟩

private theorem Env.hardCount_pos_ready_read
    {Alpha : Finset Lifetime} {Ω : Env}
    (hpos : 0 < Ω.hardCount Alpha) :
    ∃ π r, EnvRead Ω π r ∧ r.HardHead Alpha ∧
      Value.HardHead.InnerNoHard Alpha r := by
  cases Ω with
  | mk elems =>
      unfold Env.hardCount at hpos
      induction elems with
      | nil =>
          simp at hpos
      | cons e rest ih =>
          cases e with
          | frame =>
              obtain ⟨π, r, hr, hh, hf⟩ := ih (by simpa using hpos)
              refine ⟨π, r, ?_, hh, hf⟩
              cases hr with
              | base hlook hread =>
                  exact EnvRead.base (by simpa using hlook) hread
          | binding b v =>
              simp only [Env.bindings_cons_binding, List.map_cons,
                List.sum_cons] at hpos
              by_cases hp : 0 < v.hardCount Alpha
              · obtain ⟨Q, r, hr, hh, hf⟩ :=
                  Value.hardCount_pos_ready_read hp
                exact ⟨⟨0, Q⟩, r,
                  EnvRead.base (by simp [Env.lookup]) hr, hh, hf⟩
              · have hp0 : v.hardCount Alpha = 0 :=
                  Nat.eq_zero_of_not_pos hp
                simp [hp0] at hpos
                obtain ⟨π, r, hr, hh, hf⟩ := ih hpos
                exact ⟨⟨π.pos + 1, π.projs⟩, r, by
                  cases hr with
                  | base hlook hread =>
                      exact EnvRead.base (by
                        simpa [Env.lookup] using hlook) hread,
                  hh, hf⟩

private theorem Env.ReorgInvariant.pending_mutLoan_borrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α τ_f τs))
    (hpending : α₀ ∈ Alpha ∨ α ∈ Alpha) :
    ∃ (π_b : Path) (β : Option Lifetime)
      (τ_p : BC.Value) (v : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ β τ_p v) ∧
      (Path.Disjoint π_l π_b ∨
        Path.IsPrefix (π_b ++ [PathElem.deref]) π_l) ∧
      α₀ ∈ Alpha := by
  obtain ⟨π_b, β₀, β, τ_p, v, hborrow, hrelated⟩ :=
    hinv.wellFormed.mlToMb hloan
  have hfixed : β₀ = α₀ := hrelated.1.symm
  subst β₀
  have hα₀ : α₀ ∈ Alpha := by
    rcases hpending with hα₀ | hα
    · exact hα₀
    · by_contra hα₀
      have hvalid :=
        hinv.allValid.read hloan
      have hα₀Live : BC.LftLive (Γ.killSet Alpha) α₀ :=
        ⟨hvalid.1, hα₀⟩
      have hle :=
        (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan).1
      have hαLive : BC.LftLive (Γ.killSet Alpha) α :=
        (BC.IsEndableLftGroup.killSet_wellFormed
          hinv.group hinv.lftCtxWf).2 α₀ α hα₀Live hle
      exact hαLive.2 hα
  exact ⟨π_b, β, τ_p, v, hborrow,
    EnvRead.mutLoan_disjoint_or_inside hloan hborrow, hα₀⟩

noncomputable def Env.hardMutBorrowSetFor
    (Alpha : Finset Lifetime) (Ω : Env) : Finset LoanId := by
  classical
  exact Ω.loanSet.filter fun ℓ =>
    ∃ π α₀ α τ_p v,
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v) ∧
      α₀ ∈ Alpha

@[simp] theorem Env.mem_hardMutBorrowSetFor
    {Alpha : Finset Lifetime} {Ω : Env} {ℓ : LoanId} :
    ℓ ∈ Ω.hardMutBorrowSetFor Alpha ↔
      ∃ π α₀ α τ_p v,
        EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v) ∧
        α₀ ∈ Alpha := by
  classical
  constructor
  · intro h
    rw [Env.hardMutBorrowSetFor] at h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨π, α₀, α, τ_p, v, hread, hα₀⟩
    rw [Env.hardMutBorrowSetFor]
    apply Finset.mem_filter.mpr
    exact ⟨hread.loanSet_subset (by
        simp [Value.loanSet, Value.loans]),
      ⟨π, α₀, α, τ_p, v, hread, hα₀⟩⟩

private def BCValueEndableSource
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (τ : BC.Value) : Prop :=
  (∃ (Α : BC.LftSet) (τ' : BC.Value),
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α τ τ' ∧
    τ'.Endable D Δ.toBC Γ Alpha ∧
    τ'.AllValidLifetimes Γ) ∨
  ∃ (Α : BC.LftSet) (inside : Bool),
    BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ

private theorem BC.Values.AllValidLifetimes.of_forall {Γ : BC.LftCtx}
    {τs : List BC.Value} (h : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) :
    BC.Values.AllValidLifetimes Γ τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun σ hσ => h σ (by simp [hσ]))⟩

private theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value}
    (h : Values.Endable D Δ Γ Alpha vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable D Δ Γ Alpha := by
  simp only [Values.Endable] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Forgettable.tuple_get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {values : List Value}
    (h : Forgettable D Δ Γ Α inside (.tuple values))
    (i : Nat) (hi : i < values.length) :
    Forgettable D Δ Γ Α inside values[i] := by
  cases h with
  | var htarget hconstraint => cases htarget
  | tuple htarget hcomponents =>
      injection htarget
      subst_vars
      exact hcomponents i hi
  | lit htarget => cases htarget
  | mutBorrow htarget hto hsub hinner => cases htarget
  | deadMutBorrow htarget hinner => cases htarget
  | mutLoan htarget hinner => cases htarget
  | cyclicMutLoan htarget hinner => cases htarget
  | cyclicMutBorrow htarget hsub => cases htarget
  | virtualMutLoan htarget houter hinner => cases htarget
  | fakeMutLoan htarget hallow hinner => cases htarget
  | shrLoan htarget hallow hinner => cases htarget
  | shrBorrow htarget => cases htarget
  | deadShrBorrow htarget => cases htarget
  | box htarget hinner => cases htarget
  | bot htarget => cases htarget
  | adt =>
      simp only [reduceCtorEq] at *

private theorem Forgettable.adt_get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {T : String} {n? : Option Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    {values : List Value}
    (h : Forgettable D Δ Γ Α inside
      (.adt T n? cons αs τs values))
    (i : Nat) (hi : i < values.length) :
    Forgettable D Δ Γ Α inside values[i] := by
  cases h with
  | adt htarget _ _ _ _ _ _ _ hfields =>
      injection htarget
      subst_vars
      exact hfields i hi
  | var htarget hconstraint => cases htarget
  | tuple htarget hcomponents => cases htarget
  | lit htarget => cases htarget
  | mutBorrow htarget hto hsub hinner => cases htarget
  | deadMutBorrow htarget hinner => cases htarget
  | mutLoan htarget hinner => cases htarget
  | cyclicMutLoan htarget hinner => cases htarget
  | cyclicMutBorrow htarget hsub => cases htarget
  | virtualMutLoan htarget houter hinner => cases htarget
  | fakeMutLoan htarget hallow hinner => cases htarget
  | shrLoan htarget hallow hinner => cases htarget
  | shrBorrow htarget => cases htarget
  | deadShrBorrow htarget => cases htarget
  | box htarget hinner => cases htarget
  | bot htarget => cases htarget

/-- An endable, live type is its own endable source. -/
private theorem BCValueEndableSource_of_endable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hend : τ.Endable D Δ.toBC Γ Alpha) (hlive : τ.AllValidLifetimes Γ) :
    BCValueEndableSource D Δ Γ Alpha τ :=
  Or.inl ⟨∅, τ, .refl rfl, hend, hlive⟩

private theorem BCValueEndableSource_of_forgettable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ) :
    BCValueEndableSource D Δ Γ Alpha τ :=
  Or.inr ⟨Α, inside, h⟩

private theorem BCValueEndableSource_mono (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α₁ : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (hwf₀ : BC.Value.WellFormed D Δ.toBC τ₀)
    (hsub : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α₁ τ₀ τ₁)
    (hsource : BCValueEndableSource D Δ Γ Alpha τ₁) :
    BCValueEndableSource D Δ Γ Alpha τ₀ := by
  rcases hsource with
    ⟨Α₂, τ₂, h₁₂, hend, hlive⟩ |
    ⟨Α, inside, hforget⟩
  · exact Or.inl
      ⟨Α₁ ∪ Α₂, τ₂,
        BC.Subtype.trans (hsub.mono_alpha Finset.subset_union_left)
          (h₁₂.mono_alpha Finset.subset_union_right), hend, hlive⟩
  · exact Or.inr
      ⟨Α₁ ∪ Α, inside,
        (hsub.mono_alpha Finset.subset_union_left).forgettable_left hD hwf₀
          (hforget.mono_alpha Finset.subset_union_right)⟩

private def BCValueChildSources
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
    BC.Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs =>
      ∀ i (hi : i < τs.length),
        BCValueEndableSource D Δ Γ Alpha τs[i]
  /- `BC.Value.Endable`'s mutable-borrow clause recurses into the current
     type *unconditionally*, so the child of a borrow always has a genuine
     endable source and no `∨ Γ' ⊢ τ_c ≤ τ_p` escape hatch is needed by any
     producer. -/
  | .mutBorrow _ _ τ_c =>
      BCValueEndableSource D Δ Γ Alpha τ_c
  | .shrBorrow _ _ => True
  | .mutLoan _ τ =>
      BCValueEndableSource D Δ Γ Alpha τ
  | .shrLoan _ τ =>
      BCValueEndableSource D Δ Γ Alpha τ
  | .box τ =>
      BCValueEndableSource D Δ Γ Alpha τ
  /- A folded ADT exposes no BC child directly: `BC.Access` never descends into
     one. What a `Read` does reach are the *declared* field types at the ADT's
     type arguments, which is what an LLBCα field value is typed against. -/
  | .adt T βs τs' =>
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (n k : Nat) (hk : k < (T_d.fieldTypes n βs τs').length),
          BCValueEndableSource D Δ Γ Alpha (T_d.fieldTypes n βs τs')[k]
  | .cons _ _ _ _ υs =>
      ∀ k (hk : k < υs.length),
        BCValueEndableSource D Δ Γ Alpha υs[k]
  | .bot _ => True

private theorem fieldTypes_eq_nil {T_d : BC.TypeDecl} {n : Nat}
    (hn : T_d.constructors.length ≤ n)
    {αs : List (Option Lifetime)} {τs : List BC.Value} :
    T_d.fieldTypes n αs τs = [] := by
  simp [BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
    List.getElem?_eq_none hn]

private theorem BCValueChildSources_of_forgettable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ)
    (hforget :
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ) :
    BCValueChildSources D Δ Γ Alpha τ := by
  cases hforget with
  | var htarget hconstraint hmono =>
      subst_vars
      trivial
  | box htarget hinner =>
      subst_vars
      exact BCValueEndableSource_of_forgettable hinner
  | tuple htarget hcomponents =>
      subst_vars
      intro i hi
      exact BCValueEndableSource_of_forgettable
        (hcomponents i hi)
  | lit htarget =>
      subst_vars
      trivial
  | mutBorrow htarget hsub hinner =>
      subst_vars
      exact BCValueEndableSource_of_forgettable hinner
  | shrBorrow htarget =>
      subst_vars
      trivial
  | mutLoan htarget hinner hallow =>
      subst_vars
      exact BCValueEndableSource_of_forgettable hinner
  | shrLoan htarget hinner hallow =>
      subst_vars
      exact BCValueEndableSource_of_forgettable hinner
  | bot htarget =>
      subst_vars
      trivial
  | adt htarget hdB _ hlenτ hclause _ hlft hvars =>
      subst_vars
      obtain ⟨⟨_, _, _⟩, hargs⟩ := BC.Value.WellFormed.adt_iff.mp hwfτ
      intro T_d hd n k hk
      obtain rfl := hdB.unique hd
      exact BCValueEndableSource_of_forgettable
        (BC.TypeDecl.fieldTypes_forgettable hD hd hclause hlenτ.symm hargs
          hlft hvars n (List.getElem_mem hk))
  | struct htarget hdB _ _ hone hτf hfields =>
      subst_vars
      intro T_d hd n k hk
      obtain rfl := hdB.unique hd
      match n with
      | 0 => exact BCValueEndableSource_of_forgettable (hfields k hk)
      | m + 1 =>
          rw [fieldTypes_eq_nil (by omega)] at hk
          simp at hk
  | cons htarget _ _ _ _ _ hfields =>
      subst_vars
      intro k hk
      exact BCValueEndableSource_of_forgettable (hfields k hk)

/-- **A type that is itself endable and live has endable-source children.**

    This is the base of the development: the case of
    `BCValueEndableSource_childSources` where the type is its own endable
    source. -/
private theorem endable_live_childSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {τ : BC.Value} (hwfS : BC.Value.WellFormed D Δ.toBC τ)
    (hend : τ.Endable D Δ.toBC Γ Alpha) (hlive : τ.AllValidLifetimes Γ) :
    BCValueChildSources D Δ Γ Alpha τ := by
      cases τ with
      | lit =>
          trivial
      | var =>
          trivial
      | tuple τs =>
          simp only [BC.Value.Endable] at hend
          intro i hi
          exact Or.inl ⟨∅, τs[i], .refl rfl,
            BC.Values.EndableAll.get hend i hi,
            BC.Values.AllValidLifetimes.get hlive i hi⟩
      | mutBorrow α τ_p τ_c =>
          /- The recursion into the current type is unconditional, so the
             `endable-source` disjunct is available whether or not the borrow is
             pending. -/
          simp only [BC.Value.Endable] at hend
          exact Or.inl
            ⟨∅, τ_c, .refl rfl, hend.2, hlive.2.2⟩
      | shrBorrow =>
          trivial
      | mutLoan α τ =>
          simp only [BC.Value.Endable] at hend
          exact Or.inl ⟨∅, τ, .refl rfl, hend, hlive.2⟩
      | shrLoan α τ =>
          simp only [BC.Value.Endable] at hend
          exact Or.inl ⟨∅, τ, .refl rfl, hend, hlive.2⟩
      | box τ =>
          simp only [BC.Value.Endable] at hend
          exact Or.inl ⟨∅, τ, .refl rfl, hend, hlive⟩
      | bot =>
          trivial
      | adt T αs τs =>
          simp only [BC.Value.Endable] at hend
          obtain ⟨hok, T_de, hde, hsel, hforgetSel⟩ := hend
          obtain ⟨⟨T_dw, hdw, hlenα, hlenτ⟩, _⟩ :=
            BC.Value.WellFormed.adt_iff.mp hwfS
          obtain rfl := hde.unique hdw
          intro T_d hd n k hk
          obtain rfl := hde.unique hd
          exact Or.inl ⟨∅, _, .refl rfl,
            BC.TypeDecl.fieldTypes_endable hD hd hlenα hok
              (fun hg _ _ => BC.TyVarForget.tyArg
                (hD.1 T _ hd).1.2.2.2.2.1 hlenτ (hforgetSel hg))
              (fun _ => BC.Values.EndableSel.tyArg hsel) n
              (List.getElem_mem hk),
            BC.TypeDecl.fieldTypes_allLive hlive.1 hlive.2 n
              (List.getElem_mem hk)⟩
      | cons T n αs τs υs =>
          simp only [BC.Value.Endable] at hend
          intro k hk
          exact Or.inl ⟨∅, υs[k], .refl rfl,
            BC.Values.EndableAll.get hend k hk,
            BC.Values.AllValidLifetimes.get hlive.2.2 k hk⟩

/-! ### Closing `BCValueChildSources` under loan unwrapping

`BCValueEndableSource` composes along subtyping (`BCValueEndableSource_mono`)
but does not decompose; `BCValueChildSources` decomposes but does not compose.
Their conjunction is still not preserved by `Subtype-MutableLoan-Same` and
`-SharedLoan-Right`, which unwrap the *target* from `loan α τ'` to `τ'`: the
target's own child clause is `BCValueEndableSource τ'`, and the induction
hypothesis wants `BCValueChildSources τ'`.

`BCValueDeepSources` closes the predicate under exactly that unwrapping, and is
what makes the transport compositional — `Subtype-Trans` composes because the
*conclusion* is deep too. -/

private def BCValueDeepSources
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
    BC.Value → Prop
  | .mutLoan α τ =>
      BCValueChildSources D Δ Γ Alpha (.mutLoan α τ) ∧
        BCValueDeepSources D Δ Γ Alpha τ
  | .shrLoan α τ =>
      BCValueChildSources D Δ Γ Alpha (.shrLoan α τ) ∧
        BCValueDeepSources D Δ Γ Alpha τ
  | τ => BCValueChildSources D Δ Γ Alpha τ

/-- The reflexive unwrapping. -/
private theorem BCValueDeepSources.childSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {τ : BC.Value}, BCValueDeepSources D Δ Γ Alpha τ →
      BCValueChildSources D Δ Γ Alpha τ := by
  intro τ h
  match τ with
  | .mutLoan _ _ => exact h.1
  | .shrLoan _ _ => exact h.1
  | .lit _ | .var _ | .tuple _ | .mutBorrow .. | .shrBorrow ..
  | .box _ | .adt .. | .cons .. | .bot _ => exact h

/-- A loan payload is below the loan, so anything the loan is below, the payload
    is below too. -/
private theorem BC.Subtype.le_mutLoan {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} (α : Option Lifetime) (τ : BC.Value) :
    BC.Subtype D Δ.toBC Γ Α τ (.mutLoan α τ) :=
  .mutLoanSame rfl rfl (.refl rfl)

private theorem BC.Subtype.le_shrLoan {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} (α : Option Lifetime) (τ : BC.Value) :
    BC.Subtype D Δ.toBC Γ Α τ (.shrLoan α τ) :=
  .shrLoanRight rfl rfl (.refl rfl)

/-- **Entry**: an endable, live type is deeply sourced. Both `Endable` and
    `AllValidLifetimes` are transparent through loan wrappers. -/
private theorem endable_live_deepSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Value}, BC.Value.WellFormed D Δ.toBC τ →
      τ.Endable D Δ.toBC Γ Alpha → τ.AllValidLifetimes Γ →
      BCValueDeepSources D Δ Γ Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | mutLoan α τ ih =>
      intro hwf hend hlive
      rw [BC.Value.WellFormed.mutLoan_iff] at hwf
      simp only [BC.Value.Endable] at hend
      simp only [BC.Value.AllValidLifetimes] at hlive
      exact ⟨endable_live_childSources hD (by
          simpa only [BC.Value.WellFormed.mutLoan_iff] using hwf)
          (by simpa only [BC.Value.Endable] using hend)
          (by simpa only [BC.Value.AllValidLifetimes] using hlive),
        ih hwf hend hlive.2⟩
  | shrLoan α τ ih =>
      intro hwf hend hlive
      rw [BC.Value.WellFormed.shrLoan_iff] at hwf
      simp only [BC.Value.Endable] at hend
      simp only [BC.Value.AllValidLifetimes] at hlive
      exact ⟨endable_live_childSources hD (by
          simpa only [BC.Value.WellFormed.shrLoan_iff] using hwf)
          (by simpa only [BC.Value.Endable] using hend)
          (by simpa only [BC.Value.AllValidLifetimes] using hlive),
        ih hwf hend hlive.2⟩
  | lit _ | var _ | tuple _ _ | mutBorrow _ _ _ _ _ | shrBorrow _ _ _
  | box _ _ | adt _ _ _ _ | cons _ _ _ _ _ _ _ | bot _ _ =>
      intro hwf hend hlive
      exact endable_live_childSources hD hwf hend hlive

/-- Inversion of BC's `Forgettable-MutableLoan`. -/
private theorem BC.Forgettable.mutLoan_inv' {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option Lifetime} {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside (.mutLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ ∧ (inside = true ∨ BC.LftDead Γ β) := by
  cases h with
  | mutLoan htarget hinner hallow =>
      injection htarget with hβ hτ
      subst hβ
      subst hτ
      exact ⟨hinner, hallow⟩
  | var htarget _ _ => simp at htarget
  | box htarget _ => simp at htarget
  | tuple htarget _ => simp at htarget
  | lit htarget => simp at htarget
  | mutBorrow htarget _ _ => simp at htarget
  | shrBorrow htarget => simp at htarget
  | shrLoan htarget _ _ => simp at htarget
  | adt htarget _ _ _ _ _ _ => simp at htarget
  | cons htarget _ _ _ _ _ => simp at htarget
  | struct htarget _ _ _ _ _ => simp at htarget
  | bot htarget => simp at htarget

/-- Inversion of BC's `Forgettable-SharedLoan`. -/
private theorem BC.Forgettable.shrLoan_inv' {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option Lifetime} {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside (.shrLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ ∧
      (inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α, BC.LftLe Γ β γ) := by
  cases h with
  | shrLoan htarget hinner hallow =>
      injection htarget with hβ hτ
      subst hβ
      subst hτ
      exact ⟨hinner, hallow⟩
  | var htarget _ _ => simp at htarget
  | box htarget _ => simp at htarget
  | tuple htarget _ => simp at htarget
  | lit htarget => simp at htarget
  | mutBorrow htarget _ _ => simp at htarget
  | shrBorrow htarget => simp at htarget
  | mutLoan htarget _ _ => simp at htarget
  | adt htarget _ _ _ _ _ _ => simp at htarget
  | cons htarget _ _ _ _ _ => simp at htarget
  | struct htarget _ _ _ _ _ => simp at htarget
  | bot htarget => simp at htarget

/-- Inversion of BC's `Forgettable-MutableBorrow`. -/
private theorem BC.Forgettable.mutBorrow_inv' {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option Lifetime} {τ_p τ_c : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside (.mutBorrow β τ_p τ_c)) :
    BC.Subtype D Δ (Γ.kill β) ∅ τ_c τ_p ∧
      BC.Forgettable D Δ Γ ∅ true τ_c := by
  cases h with
  | mutBorrow htarget hsub hinner =>
      injection htarget with hβ hp hc
      subst hβ
      subst hp
      subst hc
      exact ⟨hsub, hinner⟩
  | var htarget _ _ => simp at htarget
  | box htarget _ => simp at htarget
  | tuple htarget _ => simp at htarget
  | lit htarget => simp at htarget
  | shrBorrow htarget => simp at htarget
  | mutLoan htarget _ _ => simp at htarget
  | shrLoan htarget _ _ => simp at htarget
  | adt htarget _ _ _ _ _ _ => simp at htarget
  | cons htarget _ _ _ _ _ => simp at htarget
  | struct htarget _ _ _ _ _ => simp at htarget
  | bot htarget => simp at htarget

/-- A forgettable type is deeply sourced: `Forgettable-MutableLoan` and
    `-SharedLoan` carry forgettability of the payload. -/
private theorem BCValueDeepSources_of_forgettable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Value} {Α : BC.LftSet} {inside : Bool},
      BC.Value.WellFormed D Δ.toBC τ →
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ →
      BCValueDeepSources D Δ Γ Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | mutLoan α τ ih =>
      intro Α inside hwf hforget
      rw [BC.Value.WellFormed.mutLoan_iff] at hwf
      obtain ⟨hinner, hallow⟩ := BC.Forgettable.mutLoan_inv' hforget
      exact ⟨BCValueChildSources_of_forgettable hD
        (by simpa only [BC.Value.WellFormed.mutLoan_iff] using hwf)
        (BC.Forgettable.mutLoan rfl hinner hallow),
        ih hwf hinner⟩
  | shrLoan α τ ih =>
      intro Α inside hwf hforget
      rw [BC.Value.WellFormed.shrLoan_iff] at hwf
      obtain ⟨hinner, hallow⟩ := BC.Forgettable.shrLoan_inv' hforget
      exact ⟨BCValueChildSources_of_forgettable hD
        (by simpa only [BC.Value.WellFormed.shrLoan_iff] using hwf)
        (BC.Forgettable.shrLoan rfl hinner hallow),
        ih hwf hinner⟩
  | lit _ | var _ | tuple _ _ | mutBorrow _ _ _ _ _ | shrBorrow _ _ _
  | box _ _ | adt _ _ _ _ | cons _ _ _ _ _ _ _ | bot _ _ =>
      intro Α inside hwf hforget
      exact BCValueChildSources_of_forgettable hD hwf hforget

set_option maxHeartbeats 1000000 in
/-- **Deep sourcing is preserved by going down a subtyping.**

    The conclusion is deep as well as the hypothesis; that is what makes
    `Subtype-Trans` a plain composition, and what lets
    `Subtype-MutableLoan-Same` and `-SharedLoan-Right` hand the unwrapped
    target to the induction hypothesis. -/
private theorem BCValueDeepSources_of_subtype {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {source target : BC.Value}
    {Α₁ : BC.LftSet}
    (hsub : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α₁ source target) :
    BCValueEndableSource D Δ Γ Alpha target →
    BCValueDeepSources D Δ Γ Alpha target →
    BC.Value.WellFormed D Δ.toBC source →
    BCValueDeepSources D Δ Γ Alpha source := by
  apply BC.Subtype.rec (t := hsub)
    (motive_1 := fun ctx _Α₀ source target _ =>
      ctx = Γ.killSet Alpha →
      BCValueEndableSource D Δ Γ Alpha target →
      BCValueDeepSources D Δ Γ Alpha target →
      BC.Value.WellFormed D Δ.toBC source →
      BCValueDeepSources D Δ Γ Alpha source)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
  case refl =>
      intros
      subst_vars
      trivial
  case transRule =>
      intro Γ₀ Α₀ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hctx hes hds hwfS
      subst Γ₀
      have hwfMid : BC.Value.WellFormed D Δ.toBC v₁ :=
        (BC.Subtype.wellFormed_iff hD h₀).mp hwfS
      exact ih₀ rfl
        (BCValueEndableSource_mono hD hwfMid h₁ hes)
        (ih₁ rfl hes hds hwfMid) hwfS
  case mutBorrow =>
      intro Γ₀ Α₀ source target α β τ_p τ'_p τ_c τ'_c
        hsource htarget hle hpromise hcurrent
        ihPromise ihCurrent hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormed.mutBorrow_iff] at hwfS
      exact BCValueEndableSource_mono hD hwfS.2.2 hcurrent hcs
  case shrBorrow =>
      intros
      subst_vars
      trivial
  case mutLoan =>
      intro Γ₀ Α₀ source target α β τ τ' hsource htarget hle hinner ih
        hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormed.mutLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS hinner hcs,
        ih rfl hcs hdeep hwfS⟩
  case shrLoan =>
      intro Γ₀ Α₀ source target α β τ τ' hsource htarget hle hinner ih
        hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormed.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS hinner hcs,
        ih rfl hcs hdeep hwfS⟩
  case box =>
      intro Γ₀ Α₀ source target τ τ' hsource htarget hinner ih
        hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormed.box_iff] at hwfS
      exact BCValueEndableSource_mono hD hwfS hinner hcs
  case tuple =>
      intro Γ₀ Α₀ source target τs τs' hsource htarget hlen hcomponents ih
        hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormed.tuple_iff] at hwfS
      intro i hi
      exact BCValueEndableSource_mono hD (hwfS _ (List.getElem_mem hi))
        (hcomponents i hi) (hcs i (by omega))
  case bot =>
      intro Γ₀ Α₀ source target τ τ_b hsource htarget hforget hcompat ihForget
        hctx hes hds hwfS
      subst Γ₀; subst source
      exact BCValueDeepSources_of_forgettable hD hwfS hforget
  case mutBorrowDeadRight =>
      intro Γ₀ Α₀ source target α τ_p τ_c htarget hdead hforget
        hcompatPromise hcompat ihForget hctx hes hds hwfS
      subst Γ₀
      exact BCValueDeepSources_of_forgettable hD hwfS hforget
  case shrBorrowDeadRight =>
      intro Γ₀ Α₀ source target α τ htarget hdead hforget hcompat ihForget
        hctx hes hds hwfS
      subst Γ₀
      exact BCValueDeepSources_of_forgettable hD hwfS hforget
  case mutLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner hforget
        ihInner ihForget hctx hes hds hwfS
      subst Γ₀; subst source
      exact BCValueDeepSources_of_forgettable hD hwfS hforget
  case mutLoanDeadLeft =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hdead hinner ih
        hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      rw [BC.Value.WellFormed.mutLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS hinner hes,
        ih rfl hes hds hwfS⟩
  case shrLoanDeadLeft =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hdead hinner ih
        hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      rw [BC.Value.WellFormed.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS hinner hes,
        ih rfl hes hds hwfS⟩
  case mutLoanSame =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner ih
        hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      simp only [BCValueChildSources] at hcs
      exact ih rfl hcs hdeep hwfS
  case shrLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner ih
        hctx hes hds hwfS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      simp only [BCValueChildSources] at hcs
      exact ih rfl hcs hdeep hwfS
  case adt =>
      intro Γ₀ Α₀ source target T T_d αs αs' τs τs' hsource htarget hdB hlenα
        hlft hlenτ hargs ihArgs hctx hes hds hwfS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      have hview : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α₀
          (.adt T αs τs) (.adt T αs' τs') :=
        .adt rfl rfl hdB hlenα hlft hlenτ hargs
      have hwfTarget : BC.Value.WellFormed D Δ.toBC (.adt T αs' τs') :=
        (hview.wellFormed_iff hD).mp hwfS
      obtain ⟨⟨T_dw, hdw, _, hlenτd⟩, hargsWf⟩ :=
        BC.Value.WellFormed.adt_iff.mp hwfS
      obtain rfl := hdB.unique hdw
      obtain ⟨⟨T_dw', hdw', hlenαd', hlenτd'⟩, hargsWf'⟩ :=
        BC.Value.WellFormed.adt_iff.mp hwfTarget
      obtain rfl := hdB.unique hdw'
      have hok : BC.SubstWfOk D T_d Δ.toBC τs τs' :=
        ⟨hD, hlenτd, hlenτd', hargsWf, hargsWf',
          List.ext_getElem (by simpa using hlenτ) (fun j h₀ h₁ => by
            simp only [List.length_map] at h₀ h₁
            simp only [List.getElem_map]
            exact (hargs j h₀).toShape)⟩
      intro T_dg hdg n k hk
      obtain rfl := hdg.unique hdB
      have hk' : k < (T_dg.fieldTypes n αs' τs').length := by
        simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
      exact BCValueEndableSource_mono hD
        (BC.TypeDecl.fieldTypes_wellFormed hD hdg hwfS k hk)
        (BC.TypeDecl.fieldTypes_subtype (Α := ∅)
          (hD.consistent hdg) (hD.wfVarianceCond hdg)
          (hD.wellFormedCtors hdg) hok hlenα hlft hlenτ hargs k hk)
        (hcs T_dg hdg n k hk')
  case cons =>
      intro Γ₀ Α₀ source target T n αs αs' τs τs' υs υs' hsource htarget
        hview hlen hcomponents ihView ihComponents hctx hes hds hwfS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormed.cons_iff] at hwfS
      intro k hk
      exact BCValueEndableSource_mono hD (hwfS.2.2 _ (List.getElem_mem hk))
        (hcomponents k hk) (hcs k (by omega))
  case consAdt =>
      intro Γ₀ Α₀ source target T T_d n αs αs' τs τs' υs τf hsource htarget
        hdB hview hn hτf hlenυ hcomponents ihView ihComponents hctx hes hds hwfS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormed.cons_iff] at hwfS
      intro k hk
      exact BCValueEndableSource_mono hD (hwfS.2.2 _ (List.getElem_mem hk))
        (hcomponents k hk) (hcs T_d hdB n k (by omega))
  case adtStruct =>
      intro Γ₀ Α₀ source target T T_d αs αs' τs τs' υs τf hsource htarget hdB
        hone hview hτf hlenυ hcomponents ihView ihComponents hctx hes hds hwfS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      intro T_dg hdg n k hk
      obtain rfl := hdB.unique hdg
      by_cases hn0 : n = 0
      · subst hn0
        have hkυ : k < υs.length := by omega
        exact BCValueEndableSource_mono hD
          (BC.TypeDecl.fieldTypes_wellFormed hD hdB hwfS k hk)
          (hcomponents k hk) (hcs k hkυ)
      · rw [fieldTypes_eq_nil (by omega)] at hk
        exact absurd hk (by simp)
  case shrLoanSubsumed =>
      intro Γ₀ Α₀ v₀ v₁ α β τ τ' hsource htarget hmem hle hinner ih
        hctx hes hds hwfS
      subst Γ₀; subst v₀; subst v₁
      rw [BC.Value.WellFormed.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS hinner hes,
        ih rfl hes hds hwfS⟩
  case covariant | contravariant | invariant => intros; trivial
  /- The remaining alternatives are `Forgettable`'s, which shares constructor
     names with `Subtype`; the third motive is `True`. -/
  case var | box | tuple | lit | mutBorrow | shrBorrow
  | mutLoan | shrLoan | bot | adt | cons | struct => intros; trivial
  case a => rfl

private theorem BCValueEndableSource_childSources {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ)
    (hsource : BCValueEndableSource D Δ Γ Alpha τ) :
    BCValueChildSources D Δ Γ Alpha τ := by
  rcases hsource with ⟨Α₂, target, hsub, hend, hlive⟩ | ⟨Α, inside, hforget⟩
  · have hwfTarget : BC.Value.WellFormed D Δ.toBC target :=
      (BC.Subtype.wellFormed_iff hD hsub).mp hwfτ
    exact (BCValueDeepSources_of_subtype hD hsub
      (BCValueEndableSource_of_endable hend hlive)
      (endable_live_deepSources hD hwfTarget hend hlive) hwfτ).childSources
  · exact BCValueChildSources_of_forgettable hD hwfτ hforget

private theorem BCValueEndableSource_mutBorrow_current {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    (hD : D.WellFormed)
    (hwf : BC.Value.WellFormed D Δ.toBC (.mutBorrow α τ_p τ_c))
    (hsource :
      BCValueEndableSource D Δ Γ Alpha
        (.mutBorrow α τ_p τ_c)) :
    BCValueEndableSource D Δ Γ Alpha τ_c := by
  exact BCValueEndableSource_childSources hD hwf hsource

/-! ### The pending-mutable-borrow variant

`BCValueEndableSource_pending_mutBorrow` picks one side of
`BCValueChildSources`'s mutable-borrow disjunction, so it is not a corollary of
`BCValueEndableSource_childSources`. It gets its own — much smaller — deep
predicate: `Value.Endable`'s own mutable-borrow clause is *pending-aware*, and
what survives subtyping is its `Γ'`-dead form, because
`Γ' ⊢ β ≤ α` and `Γ' ⊢ dead(α)` give `Γ' ⊢ dead(β)` outright (`Lft-Le-Dead`).
Every other head carries no information, which is what keeps the induction
short. -/

/-- Killing an already-dead lifetime is a no-op. -/
private theorem killDead_eq_self {Γ₀ : BC.LftCtx} (h : LftCtxWellFormed Γ₀)
    {α : Option Lifetime} (hdead : BC.LftDead Γ₀ α) : Γ₀.kill α = Γ₀ := by
  cases α with
  | none => rfl
  | some a =>
      have hnl : ¬ BC.LftLive Γ₀ a := h.not_live_of_dead hdead
      cases Γ₀ with
      | mk live frozen constraints =>
          simp only [BC.LftCtx.kill, BC.LftCtx.mk.injEq]
          exact ⟨Set.sdiff_singleton_eq_self hnl,
            Set.sdiff_singleton_eq_self (fun hm => hnl (h.1 hm)), trivial⟩

private def BCValueDeadBorrow
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
    BC.Value → Prop
  | .mutBorrow α τ_p τ_c =>
      BC.LftDead (Γ.killSet Alpha) α →
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ τ_c τ_p
  | .mutLoan _ τ => BCValueDeadBorrow D Δ Γ Alpha τ
  | .shrLoan _ τ => BCValueDeadBorrow D Δ Γ Alpha τ
  | _ => True

/-- Entry: this is where `Value.Endable`'s pending form is converted into the
    `Γ'`-dead form, using that a value's lifetimes are live in `Γ`. -/
private theorem endable_live_deadBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ : LftCtxWellFormed Γ) (hgroup : BC.IsEndableLftGroup Γ Alpha) :
    ∀ {τ : BC.Value}, τ.Endable D Δ.toBC Γ Alpha → τ.AllValidLifetimes Γ →
      BCValueDeadBorrow D Δ Γ Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | mutBorrow α τ_p τ_c _ _ =>
      intro hend hlive hdead
      simp only [BC.Value.AllValidLifetimes] at hlive
      have hpending : α = none ∨ BC.LftMem α Alpha := by
        cases α with
        | none => exact Or.inl rfl
        | some a =>
            exact Or.inr (BC.IsEndableLftGroup.mem_of_dead_killSet
              hgroup hΓ hlive.1 hdead)
      simp only [BC.Value.Endable] at hend
      exact hend.1 hpending
  | mutLoan α τ ih =>
      intro hend hlive
      simp only [BC.Value.Endable] at hend
      simp only [BC.Value.AllValidLifetimes] at hlive
      exact ih hend hlive.2
  | shrLoan α τ ih =>
      intro hend hlive
      simp only [BC.Value.Endable] at hend
      simp only [BC.Value.AllValidLifetimes] at hlive
      exact ih hend hlive.2
  | lit _ | var _ | tuple _ _ | shrBorrow _ _ _ | box _ _
  | adt _ _ _ _ | cons _ _ _ _ _ _ _ | bot _ _ =>
      intro _ _
      trivial

/-- A forgettable type is dead-borrow sound: `Forgettable-MutableBorrow` states
    its subtyping premise at `Γ'.kill α`, which a dead `α` collapses to `Γ'`. -/
private theorem BCValueDeadBorrow_of_forgettable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ' : LftCtxWellFormed (Γ.killSet Alpha)) :
    ∀ {τ : BC.Value} {Α : BC.LftSet} {inside : Bool},
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ →
      BCValueDeadBorrow D Δ Γ Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | mutBorrow α τ_p τ_c _ _ =>
      intro Α inside hforget hdead
      obtain ⟨hsub, _⟩ := BC.Forgettable.mutBorrow_inv' hforget
      rwa [killDead_eq_self hΓ' hdead] at hsub
  | mutLoan α τ ih =>
      intro Α inside hforget
      exact ih (BC.Forgettable.mutLoan_inv' hforget).1
  | shrLoan α τ ih =>
      intro Α inside hforget
      exact ih (BC.Forgettable.shrLoan_inv' hforget).1
  | lit _ | var _ | tuple _ _ | shrBorrow _ _ _ | box _ _
  | adt _ _ _ _ | cons _ _ _ _ _ _ _ | bot _ _ =>
      intro _ _ _
      trivial

set_option maxHeartbeats 1000000 in
/-- **Dead-borrow soundness is preserved by going down a subtyping.** -/
private theorem BCValueDeadBorrow_of_subtype {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ' : LftCtxWellFormed (Γ.killSet Alpha))
    {source target : BC.Value}
    {Α₁ : BC.LftSet}
    (hsub : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α₁ source target) :
    BCValueDeadBorrow D Δ Γ Alpha target →
    BCValueDeadBorrow D Δ Γ Alpha source := by
  apply BC.Subtype.rec (t := hsub)
    (motive_1 := fun ctx _Α₀ source target _ =>
      ctx = Γ.killSet Alpha →
      BCValueDeadBorrow D Δ Γ Alpha target →
      BCValueDeadBorrow D Δ Γ Alpha source)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
  case transRule =>
      intro Γ₀ Α₀ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hctx hd
      subst Γ₀
      exact ih₀ rfl (ih₁ rfl hd)
  case mutBorrow =>
      intro Γ₀ Α₀ source target α β τ_p τ'_p τ_c τ'_c hsource htarget hle
        hpromise hcurrent ihPromise ihCurrent hctx hd
      subst Γ₀; subst source; subst target
      intro hdead
      exact BC.Subtype.trans hcurrent
        (BC.Subtype.trans (hd (BC.LftDead.leDead hdead hle)) hpromise)
  case mutLoan | shrLoan =>
      intro Γ₀ Α₀ source target α β τ τ' hsource htarget hle hinner ih hctx hd
      subst Γ₀; subst source; subst target
      exact ih rfl hd
  case mutLoanDeadLeft | shrLoanDeadLeft =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hdead hinner ih hctx hd
      subst Γ₀; subst source; subst target
      exact ih rfl hd
  case mutLoanSame | shrLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner ih hctx hd
      subst Γ₀; subst source; subst target
      exact ih rfl hd
  case bot =>
      intro Γ₀ Α₀ source target τ τ_b hsource htarget hforget hcompat ihForget
        hctx hd
      subst Γ₀; subst source
      exact BCValueDeadBorrow_of_forgettable hΓ' hforget
  case mutBorrowDeadRight =>
      intro Γ₀ Α₀ source target α τ_p τ_c htarget hdead hforget hcompatPromise
        hcompat ihForget hctx hd
      subst Γ₀
      exact BCValueDeadBorrow_of_forgettable hΓ' hforget
  case shrBorrowDeadRight =>
      intro Γ₀ Α₀ source target α τ htarget hdead hforget hcompat ihForget hctx hd
      subst Γ₀
      exact BCValueDeadBorrow_of_forgettable hΓ' hforget
  case mutLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner hforget ihInner
        ihForget hctx hd
      subst Γ₀; subst source
      exact BCValueDeadBorrow_of_forgettable hΓ' hforget
  /- Every remaining source head carries no dead-borrow information.
     `Subtype-Refl` included: a reflexive step relates a mutable borrow to
     itself, and its clause is an implication whose conclusion is its own
     hypothesis. -/
  case refl =>
      intro Γ₀ Α₀ source target heq hctx hd
      subst Γ₀; subst heq
      exact hd
  case shrLoanSubsumed =>
      intro Γ₀ Α₀ v₀ v₁ α β τ τ' hsource htarget hmem hle hinner ih hctx hd
      subst Γ₀; subst v₀; subst v₁
      exact ih rfl hd
  case shrBorrow | box | tuple | adt | cons | consAdt | adtStruct =>
      intros
      subst_vars
      trivial
  case covariant | contravariant | invariant => intros; trivial
  case var | box | tuple | lit | mutBorrow | shrBorrow
  | mutLoan | shrLoan | bot | adt | cons | struct => intros; trivial
  case a => rfl

private theorem BCValueEndableSource_pending_mutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ : LftCtxWellFormed Γ)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    (hpending : α = none ∨ BC.LftMem α Alpha)
    (hwf : BC.Value.WellFormed D Δ.toBC (.mutBorrow α τ_p τ_c))
    (hsource :
      BCValueEndableSource D Δ Γ Alpha
        (.mutBorrow α τ_p τ_c)) :
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ τ_c τ_p := by
  have hΓ' : LftCtxWellFormed (Γ.killSet Alpha) :=
    BC.IsEndableLftGroup.killSet_wellFormed hgroup hΓ
  have hdead : BC.LftDead (Γ.killSet Alpha) α := by
    rcases hpending with rfl | hpending
    · exact BC.LftDead.empty
    · cases α with
      | none => exact BC.LftDead.empty
      | some a => exact BC.LftDead.mem (fun hlive => hlive.2 hpending)
  rcases hsource with ⟨Α₂, target, hsub, hend, hlive⟩ | ⟨Α, inside, hforget⟩
  · exact BCValueDeadBorrow_of_subtype hΓ' hsub
      (endable_live_deadBorrow hΓ hgroup hend hlive) hdead
  · exact BCValueDeadBorrow_of_forgettable hΓ' hforget hdead

private theorem Env.ReorgInvariant.mutBorrow_current_pending {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ α₀ α τ_p v))
    (hα₀ : α₀ ∈ Alpha) :
    α = none ∨ BC.LftMem α Alpha := by
  cases α with
  | none =>
      exact Or.inl rfl
  | some β =>
      right
      simp only [BC.LftMem]
      have htargetWf :=
        Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread
      have htargetValid :=
        hinv.allValid.read hread
      by_contra hβ
      have hβLive : BC.LftLive (Γ.killSet Alpha) β :=
        ⟨htargetValid.2.1, hβ⟩
      have hα₀Live :=
        (BC.IsEndableLftGroup.killSet_wellFormed
          hinv.group hinv.lftCtxWf).2 β α₀
          hβLive htargetWf.1
      exact hα₀Live.2 hα₀

private inductive Value.EndableEvidence
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (v : Value) : Prop where
  | endable : ∀ {source : Value},
      v = source →
      source.Endable D Δ Γ Alpha →
      EndableEvidence D Δ Γ Alpha v
  | forgettable : ∀ {source : Value} {Α : BC.LftSet}
      {inside : Bool},
      v = source →
      Forgettable D Δ (Γ.killSet Alpha) Α inside source →
      EndableEvidence D Δ Γ Alpha v
  | source : ∀ {source : Value},
      v = source →
      BCValueEndableSource D Δ Γ Alpha source.toBC →
      EndableEvidence D Δ Γ Alpha v

private theorem Value.EndableEvidence.of_hasType (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {allowDead : Bool}
    {v : Value} {τ_p τ_f : BC.Value}
    (hwfv : v.WellFormed D Δ (Γ.killSet Alpha) Α allowDead)
    (htype : HasType D Δ (Γ.killSet Alpha) Α v τ_p)
    (hfuture : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α τ_p τ_f)
    (hsource : BCValueEndableSource D Δ Γ Alpha τ_f) :
    v.EndableEvidence D Δ Γ Alpha := by
  obtain ⟨τ_v, hto, hsub⟩ := htype
  have hsub' :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α v.toBC τ_f := by
    rw [hto.toBC_eq]
    exact BC.Subtype.trans hsub hfuture
  exact .source rfl
    (BCValueEndableSource_mono hD hwfv.toBC hsub' hsource)

private def EndableTargetShape
    (ℓ : LoanId) (target : Value) : Prop :=
  (∃ α₀ α τ_p current,
    target = .mutBorrow ℓ α₀ α τ_p current) ∨
  ∃ vis α₀ α τ_f τs,
    target = .mutLoan vis ℓ α₀ α τ_f τs

private def EndableTargetFact
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (ℓ : LoanId) (target : Value) : Prop :=
  (∃ α₀ α τ_p current,
    target = .mutBorrow ℓ α₀ α τ_p current ∧
    ((α = none ∨ BC.LftMem α Alpha) →
      HasType D Δ (Γ.killSet Alpha) ∅ current τ_p)) ∨
  ∃ vis α₀ α τ_f τs,
    target = .mutLoan vis ℓ α₀ α τ_f τs ∧
    BCValueEndableSource D Δ Γ Alpha τ_f

/-- **A field of a folded ADT inherits the ADT's endable-source evidence.**

    BC sees a folded LLBCα ADT as `T⟨βs, τs'⟩` and has no projection into it, so
    the link between the ADT and its LLBCα field values goes through the
    *declared* field types: `Value.WellFormed` types `vs[i]` against
    `(D.lookup T).fieldTypes n βs τs'` whenever the value is not seen as a
    constructor application, and `BCValueChildSources` carries the endable-source
    evidence of the folded ADT down to those same field types. -/
private theorem BCValueEndableSource_foldedAdt_field {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {T : String} {n? : Option Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    {vs : List Value} {i : Nat} {Α : BC.LftSet} {allowDead : Bool}
    (hD : D.WellFormed)
    (hwf : Value.WellFormed D Δ (Γ.killSet Alpha) Α
      (.adt T n? cons αs τs vs) allowDead)
    (hcons : cons = false) (hi : i < vs.length)
    (hsource : BCValueEndableSource D Δ Γ Alpha (.adt T αs τs)) :
    BCValueEndableSource D Δ Γ Alpha vs[i].toBC := by
  obtain ⟨⟨T_d, hd, _, _, n, _, _, hfields⟩, hwfvs, hwfAdt⟩ := hwf
  obtain ⟨hlenf, _, hhas⟩ := hfields _ rfl
  have hiField : i < (T_d.fieldTypes n αs τs).length := by
    rw [← hlenf]; exact hi
  obtain ⟨τ₀, hto, hsub⟩ := hhas hcons i hi hiField
  refine BCValueEndableSource_mono hD
    (Values.WellFormed.get hwfvs i hi).toBC (hto.toBC_eq ▸ hsub) ?_
  exact BCValueEndableSource_childSources hD hwfAdt hsource T_d hd n i hiField

/-! ### Carrying the endable evidence down a read

Descending from a binding to an arbitrary environment position keeps
`Value.EndableEvidence` alive at *every* construct, because both endability
predicates recurse into the current value *unconditionally*. The descent
therefore never needs to consult a borrow's matching loan:

* at a pending mutable borrow, `Value.Endable` yields `v_c.Endable` directly;
* at a cyclic mutable borrow, whose retained value is invisible to BC, the
  stored current type `τ_c` carries the evidence and `Value.WellFormed` types
  the retained value at it.

Correspondingly `BCValueChildSources`' mutable-borrow clause is the plain
`BCValueEndableSource τ_c`, with no `∨ Γ' ⊢ τ_c ≤ τ_p` escape hatch. -/

private theorem Env.ReorgInvariant.read_endableTarget {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {source target : Value} {π : Path} {Α : BC.LftSet}
    (henv : EnvRead Ω π source)
    (hwf : source.WellFormed D Δ (Γ.killSet Alpha) Α true)
    (hvalid : source.AllValidLifetimes Γ)
    (hevidence : source.EndableEvidence D Δ Γ Alpha)
    {P : PathElems} (hread : Read source P target)
    {ℓ : LoanId} (hshape : EndableTargetShape ℓ target) :
    EndableTargetFact D Δ Γ Alpha ℓ target := by
  induction hread generalizing π Α with
  | base hP htarget =>
      subst_vars
      rcases hshape with
        ⟨α₀, α, τ_p, current, heq⟩ |
        ⟨vis, α₀, α, τ_f, τs, heq⟩
      · subst_vars
        left
        refine ⟨α₀, α, τ_p, current, rfl, ?_⟩
        intro hpending
        cases hevidence with
        | endable heq hend =>
            subst_vars
            simp only [Value.Endable] at hend
            exact hend.1 hpending
        | forgettable heq hforget =>
            subst_vars
            have hsource :
                BCValueEndableSource D Δ Γ Alpha
                  (.mutBorrow α τ_p current.toBC) := by
              exact BCValueEndableSource_of_forgettable
                (by simpa [Value.toBC] using hforget.toBC)
            have hsub :=
              BCValueEndableSource_pending_mutBorrow
                hinv.lftCtxWf hinv.group hpending
                (by simpa only [Value.toBC] using hwf.toBC) hsource
            exact ⟨current.toBC, ToBC.total (v := current)
              (Value.WellFormed.consIndexed _ hwf.2.2.1), hsub⟩
        | source heq hsource =>
            subst_vars
            have hsource' :
                BCValueEndableSource D Δ Γ Alpha
                  (.mutBorrow α τ_p current.toBC) := by
              simpa [Value.toBC] using hsource
            have hsub :=
              BCValueEndableSource_pending_mutBorrow
                hinv.lftCtxWf hinv.group hpending
                (by simpa only [Value.toBC] using hwf.toBC) hsource'
            exact ⟨current.toBC, ToBC.total (v := current)
              (Value.WellFormed.consIndexed _ hwf.2.2.1), hsub⟩
      · subst_vars
        right
        refine ⟨vis, α₀, α, τ_f, τs, rfl, ?_⟩
        have hlatest :
            BCValueEndableSource D Δ Γ Alpha
              (latestFuture τ_f τs) := by
          cases hevidence with
          | endable heq hend =>
              subst_vars
              simp only [Value.Endable] at hend
              exact Or.inl
                ⟨∅, latestFuture τ_f τs, .refl rfl,
                  hend,
                  BC.Value.AllValidLifetimes.latestFuture
                    hvalid.2.2.1 hvalid.2.2.2⟩
          | forgettable heq hforget =>
              subst_vars
              cases vis with
              | true =>
                  /- `ToBc-MutLoan-Visible`: BC sees the loan wrapper, so the
                     future view's evidence is the wrapper's child evidence. -/
                  have hwhole :
                      BCValueEndableSource D Δ Γ Alpha
                        (.mutLoan (some α)
                          (latestFuture τ_f τs)) :=
                    BCValueEndableSource_of_forgettable
                      (by simpa [Value.toBC] using hforget.toBC)
                  simpa [BCValueChildSources] using
                    BCValueEndableSource_childSources
                      hinv.wellFormed.declsWf
                      (by simpa only [Value.toBC] using hwf.toBC) hwhole
              | false =>
                  /- `ToBc-MutLoan-Hidden`: BC sees the future view itself. -/
                  exact BCValueEndableSource_of_forgettable
                    (by simpa [Value.toBC] using hforget.toBC)
          | source heq hsource =>
              subst_vars
              cases vis with
              | true =>
                  have hwhole :
                      BCValueEndableSource D Δ Γ Alpha
                        (.mutLoan (some α)
                          (latestFuture τ_f τs)) := by
                    simpa [Value.toBC] using hsource
                  simpa [BCValueChildSources] using
                    BCValueEndableSource_childSources
                      hinv.wellFormed.declsWf
                      (by simpa only [Value.toBC] using hwf.toBC) hwhole
              | false =>
                  simpa [Value.toBC] using hsource
        exact BCValueEndableSource_mono hinv.wellFormed.declsWf
          hwf.2.2.2.1
          (hwf.2.2.1.baseToLatest hinv.wellFormed.declsWf
            hwf.2.2.2.1) hlatest
  | var hvalue hP hinner ih =>
      subst_vars
      obtain ⟨_, _, hwfInner, _, hfrozen, _⟩ := hwf
      have henv' := henv.append
        (Read.var rfl rfl (Read.base rfl rfl))
      refine ih henv' hwfInner hvalid ?_ hshape
      exact .endable rfl
        (Value.Endable.of_wellFormed_frozen
          (fun γ hmem => by
            change γ ∈ Γ.frozen \ (Alpha : Set Lifetime) at hmem
            exact hmem.1)
          hwfInner hfrozen hinv.group)
  | derefBox hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.derefBox rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf hvalid ?_ hshape
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            exact .endable rfl (by
              simpa only [Value.Endable] using hend)
        | forgettable heq hforget =>
            subst_vars
            cases hforget with
            | box htarget hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            exact .source rfl (by
              simpa [Value.toBC, BCValueChildSources] using
                BCValueEndableSource_childSources hinv.wellFormed.declsWf
                   (by simpa only [Value.toBC] using hwf.toBC) hsource)
  | @derefMutBorrow v target k α₀ α τ_p current
      projs Pi hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf.2.2.1 hvalid.2.2.2 ?_ hshape
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            /- `Value.Endable` always carries the endability of the current
               value, so the pending case does not have to go through the
               promised type. -/
            simp only [Value.Endable] at hend
            exact .endable rfl hend.2
        | forgettable heq hforget =>
            subst_vars
            cases hforget with
            | mutBorrow htarget hto hsub hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            have hwhole :
                BCValueEndableSource D Δ Γ Alpha
                  (.mutBorrow α τ_p current.toBC) := by
              simpa [Value.toBC] using hsource
            exact .source rfl
              (BCValueEndableSource_mutBorrow_current
                hinv.wellFormed.declsWf
                (by simpa only [Value.toBC] using hwf.toBC) hwhole)
  | @cyclicMutBorrow v target v_c k β σ_p σ_c projs Pi
      hvalue hP hinner ih =>
      /- `Read-CyclicMutableBorrow`: BC does not see the retained value, but the
         borrow *stores* its current type `σ_c`, `Value.WellFormed` types the
         retained value at it, and each of the three forms of evidence at the
         borrow yields an endable source for `σ_c` — endability because
         `Value.Endable`'s clause is BC's own on the projection, whose recursion
         into the current type is unconditional; forgettability because
         `Forgettable-CyclicMutableBorrow` states its obligation directly on
         `σ_c`; and an endable source because BC's projection is
         `mut_borrow β σ_p σ_c`. -/
      subst_vars
      have henv' := henv.append
        (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
      have hcurrentSource : BCValueEndableSource D Δ Γ Alpha σ_c := by
        cases hevidence with
        | endable heq hend =>
            subst_vars
            simp only [Value.Endable, BC.Value.Endable] at hend
            exact Or.inl ⟨∅, σ_c, .refl rfl, hend.2, hvalid.2.2.1⟩
        | forgettable heq hforget =>
            subst_vars
            cases hforget with
            | cyclicMutBorrow htarget hsub hforgetInner =>
                injection htarget
                subst_vars
                exact Or.inr ⟨_, _, hforgetInner⟩
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            exact BCValueEndableSource_mutBorrow_current
              hinv.wellFormed.declsWf
              (by simpa only [Value.toBC] using hwf.toBC)
              (by simpa [Value.toBC] using hsource)
      exact ih henv' hwf.2.2.2.1 hvalid.2.2.2
        (Value.EndableEvidence.of_hasType hinv.wellFormed.declsWf
          hwf.2.2.2.1 hwf.2.2.1 (BC.Subtype.refl rfl) hcurrentSource)
        hshape
  | deadMutBorrow hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.deadMutBorrow rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.2.2.2.2.1 hvalid.2.2.2
        (.forgettable rfl hwf.2.2.2.1)
        hshape
  | deadShrBorrow hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.deadShrBorrow rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.2.2.2.1 hvalid.2.2
        (.forgettable rfl hwf.2.2.1)
        hshape
  | virtualMutLoan hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.1 hvalid.2.2.1
        (.forgettable rfl hwf.2.2.2.2.1)
        hshape
  | fakeMutLoan hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf hvalid.2 ?_ hshape
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            exact .endable rfl (by
              simpa only [Value.Endable] using hend)
        | forgettable heq hforget =>
            subst_vars
            cases hforget with
            | fakeMutLoan htarget hallow hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            exact .source rfl (by
              simpa [Value.toBC, BCValueChildSources] using
                BCValueEndableSource_childSources hinv.wellFormed.declsWf
                   (by simpa only [Value.toBC] using hwf.toBC) hsource)
  | bot hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.bot rfl rfl (Read.base rfl rfl))
      exact ih henv' hwf.2.2.1 hvalid
        (.forgettable rfl hwf.1)
        hshape
  | @shrLoan _ _ _ vis _ _ _ _ hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      refine ih henv' hwf.2 hvalid.2 ?_ hshape
      · cases hevidence with
        | endable heq hend =>
            subst_vars
            exact .endable rfl (by
              simpa only [Value.Endable] using hend)
        | forgettable heq hforget =>
            subst_vars
            cases hforget with
            | shrLoan htarget hallow hforgetInner =>
                injection htarget
                subst_vars
                exact .forgettable rfl hforgetInner
            | _ => simp only [reduceCtorEq] at *
        | source heq hsource =>
            subst_vars
            refine .source rfl ?_
            cases vis with
            | true =>
                simpa [Value.toBC, BCValueChildSources] using
                  BCValueEndableSource_childSources
                    hinv.wellFormed.declsWf
                    (by simpa only [Value.toBC] using hwf.toBC) hsource
            | false =>
                simpa only [Value.toBC] using hsource
  | @fieldTuple _ _ component values index _ Q
      hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append
        (Read.fieldTuple rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf index hi
      have hvalidComponent :=
        Values.AllValidLifetimes.get hvalid index hi
      rw [hget] at hwfComponent hvalidComponent
      refine ih henv' hwfComponent hvalidComponent ?_ hshape
      · cases hevidence with
        | endable heq hend =>
            have hendTuple :
                (Value.tuple values).Endable
                  D Δ Γ Alpha :=
              heq.symm ▸ hend
            simp only [Value.Endable] at hendTuple
            exact .endable rfl
              (by
                have hcomponent :=
                  Values.Endable.get hendTuple index hi
                rwa [hget] at hcomponent)
        | forgettable heq hforget =>
            have hforgetTuple := heq.symm ▸ hforget
            have hforgetComponent :=
              hforgetTuple.tuple_get index hi
            rw [hget] at hforgetComponent
            exact .forgettable rfl hforgetComponent
        | source heq hsource =>
            have hsourceTuple :
                BCValueEndableSource D Δ Γ Alpha
                  (Value.tuple values).toBC :=
              heq.symm ▸ hsource
            exact .source rfl
              (by
                have hs :=
                  BCValueEndableSource_childSources hinv.wellFormed.declsWf
                     (by simpa only [Value.toBC] using hwf.toBC) hsourceTuple
                simp only [Value.toBC, BCValueChildSources] at hs
                have hcomponentSource :=
                  hs index (by simpa using hi)
                simpa only [List.getElem_map, hget] using
                  hcomponentSource)
  | @fieldAdt _ _ component T n? consFlag αs τs values index _ Q
      hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append
        (Read.fieldAdt rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf.2.1 index hi
      have hvalidComponent :=
        Values.AllValidLifetimes.get hvalid.2.2 index hi
      rw [hget] at hwfComponent hvalidComponent
      refine ih henv' hwfComponent hvalidComponent ?_ hshape
      · cases hevidence with
        | endable heq hend =>
            have hendAdt :
                (Value.adt T n? consFlag αs τs values).Endable
                  D Δ Γ Alpha :=
              heq.symm ▸ hend
            cases consFlag with
            | false =>
                simp only [Value.Endable] at hendAdt
                obtain ⟨⟨T_d, hd, _, _, n, hn, _, hfields⟩,
                    _, hwfAdt⟩ := hwf
                have hfieldData := hfields
                  (T_d.fieldTypes n αs τs) rfl
                have hiField :
                    index < (T_d.fieldTypes n αs τs).length := by
                  rw [← hfieldData.1]
                  exact hi
                have htype :=
                  hfieldData.2.2 rfl index hi hiField
                rw [hget] at htype
                obtain ⟨⟨T_dw, hdw, hlenβ, hlenτ⟩, _⟩ :=
                  BC.Value.WellFormed.adt_iff.mp hwfAdt
                obtain rfl := hd.unique hdw
                have hendBC :
                    (BC.Value.adt T αs τs).Endable
                      D Δ.toBC Γ Alpha :=
                  hendAdt
                simp only [BC.Value.Endable] at hendBC
                obtain ⟨hok, T_de, hde, hsel, hforgetSel⟩ := hendBC
                obtain rfl := hde.unique hd
                have hendField :=
                  BC.TypeDecl.fieldTypes_endable
                    hinv.wellFormed.declsWf hd hlenβ
                    hok
                    (fun hg _ _ =>
                      BC.TyVarForget.tyArg
                        (hinv.wellFormed.declsWf.1 T _ hd).1.2.2.2.2.1
                        hlenτ (hforgetSel hg))
                    (fun _ => BC.Values.EndableSel.tyArg hsel)
                    n (List.getElem_mem hiField)
                have hliveField :=
                  BC.TypeDecl.fieldTypes_allLive
                    hvalid.1
                    (BC.Values.AllValidLifetimes.of_forall hvalid.2.1) n
                    (List.getElem_mem hiField)
                exact Value.EndableEvidence.of_hasType
                  hinv.wellFormed.declsWf hwfComponent htype
                  (.refl rfl)
                  (Or.inl ⟨∅, _, .refl rfl, hendField, hliveField⟩)
            | true =>
                simp only [Value.Endable] at hendAdt
                exact .endable rfl
                  (by
                    have hcomponent :=
                      hendAdt values[index] (List.getElem_mem hi)
                    rwa [hget] at hcomponent)
        | forgettable heq hforget =>
            have hforgetAdt := heq.symm ▸ hforget
            have hcomponent :=
              Forgettable.adt_get hforgetAdt index hi
            rw [hget] at hcomponent
            exact .forgettable rfl hcomponent
        | source heq hsource =>
            have hsourceAdt :
                BCValueEndableSource D Δ Γ Alpha
                  (Value.adt T n? consFlag αs τs values).toBC :=
              heq.symm ▸ hsource
            refine .source rfl ?_
            have hunfold :
                ∀ (n : Nat),
                  n? = some n → consFlag = true →
                  BCValueEndableSource D Δ Γ Alpha component.toBC := by
              intro n hn hcons
              subst hn
              subst hcons
              simp only [Value.toBC] at hsourceAdt
              have hs :=
                BCValueEndableSource_childSources hinv.wellFormed.declsWf
                  (by simpa only [Value.toBC] using hwf.toBC) hsourceAdt
              simp only [BCValueChildSources] at hs
              have hcomponentSource :=
                hs index (by simpa using hi)
              simpa only [List.getElem_map, hget] using
                hcomponentSource
            cases n? with
            | none =>
                obtain ⟨_, _, _, _, _, hn, _⟩ := hwf.1
                exact absurd hn (by simp)
            | some n =>
                cases consFlag with
                | false =>
                    simp only [Value.toBC] at hsourceAdt
                    simpa only [hget] using
                      BCValueEndableSource_foldedAdt_field
                        hinv.wellFormed.declsWf hwf rfl hi hsourceAdt
                | true => exact hunfold n rfl rfl

/-- **The endable evidence available at a read of the current frame.**

    A read starts at a binding: a named one is `Endable` (`Env.ReorgInvariant`'s
    conjunct 3), an anonymous one is `Forgettable` (conjunct 8). Both are
    `Value.EndableEvidence`, which `read_endableTarget` then carries down to the
    read target.

    Conjunct 3 is the reference's `endable(D, Δ, Γ, Α, Ω)`
    (`doc/Proofs/llbca.typ`, § Reorganizations), which sees the named bindings of
    the current frame only — hence `hcur`. This costs nothing: every read this
    phase has to give back mentions a concrete lifetime of `Α`, and by the frame
    dichotomy (`Env.lt_curFrame_of_envRead_mutBorrow`) such a read is in the
    current frame. Conjunct 8, `Env.AnonDroppable`, is a whole-environment
    invariant and needs no such restriction. -/
private theorem Env.ReorgInvariant.envRead_endableTargetFact {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {target : Value} {ℓ : LoanId}
    (htarget : EnvRead Ω π target)
    (hcur : π.pos < Ω.curFrame.bindings.length)
    (hshape : EndableTargetShape ℓ target) :
    EndableTargetFact D Δ Γ Alpha ℓ target := by
  cases htarget with
  | @base root hlook hinner =>
      obtain ⟨binding, hget, hroot⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hmem : binding ∈ Ω.bindings :=
        List.mem_of_getElem? hget
      have hmemCur : binding ∈ Ω.curFrame.bindings :=
        List.mem_of_getElem?
          (by rw [Env.curFrame_bindings_getElem? hcur]; exact hget)
      have hrootRead : EnvRead Ω ⟨π.pos, []⟩ root :=
        EnvRead.base hlook (Read.base rfl rfl)
      have hrootWf :=
        Env.wellFormed_read_at hinv.wellFormed.bindingsWf hrootRead
      have hrootValid :=
        hinv.allValid.read hrootRead
      have hevidence :
          root.EndableEvidence D Δ Γ Alpha := by
        obtain ⟨binder, root'⟩ := binding
        change root' = root at hroot
        subst root'
        cases binder with
        | mk binder ty =>
            cases binder with
            | named x =>
                exact .endable rfl (hinv.endable hmemCur)
            | anon =>
                have hanon :
                    Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω :=
                  hinv.anonDroppable
                exact .forgettable rfl
                  (hanon (b := ⟨.anon, ty⟩) (v := root) hmem rfl)
      exact hinv.read_endableTarget hrootRead hrootWf hrootValid
        hevidence hinner hshape

/-- **A pending mutable borrow's retained value has its loan's future type.**

    Two halves, both already at `Γ∖Α` so no context transport is needed:

    * `Value.Endable`'s mutable-borrow clause reads
      `if α = ∅ ∨ α ∈ Α then Γ∖Α ⊢ v : τ_p else …`, and a borrow whose fixed
      lifetime is being ended is pending (`mutBorrow_current_pending`), so the
      `then` branch applies;
    * `Env.WellFormed.mlToMb` relates the loan to *that* borrow (unicity of
      mutable borrows) with `relatedMutb`, whose second component is
      `Γ∖Α ⊢ τ_p ≤ τ_f`.

    Composing the two inside `HasType` gives `Γ∖Α ⊢ v : τ_f`. No induction over
    the borrow graph is involved — that graph is cyclic. -/
private theorem Env.ReorgInvariant.pending_mutBorrow_hasFutureType {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ α₀ α τ_p v))
    (hα₀ : α₀ ∈ Alpha)
    {π_l : Path} {vis : Bool} {α_l : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hloan : EnvRead Ω π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs)) :
    HasType D Δ (Γ.killSet Alpha) ∅ v τ_f := by
  have htarget :=
    hinv.envRead_endableTargetFact hread
      (Env.lt_curFrame_of_envRead_mutBorrow hinv.group hinv.outerFrozen
        hread hα₀)
      (Or.inl ⟨α₀, α, τ_p, v, rfl⟩)
  have hpromise :
      HasType D Δ (Γ.killSet Alpha) ∅ v τ_p := by
    rcases htarget with
      ⟨α'₀, α', τ'_p, current', heq, htype⟩ |
      ⟨vis', α'₀, α', τ'_f, τs', heq, hsource⟩
    · injection heq
      subst_vars
      exact htype
        (hinv.mutBorrow_current_pending hread hα₀)
    · simp at heq
  obtain ⟨π'_b, α'₀, α', τ'_p, current',
      hborrow', hfixed, hrelated⟩ :=
    hinv.wellFormed.mlToMb hloan
  have hpath :=
    hinv.wellFormed.mbUnique hread hborrow'
  subst π'_b
  have hvalue := EnvRead.det hread hborrow'
  injection hvalue
  subst_vars
  obtain ⟨τ_v, hto, hsub⟩ := hpromise
  exact ⟨τ_v, hto, BC.Subtype.trans hsub hrelated⟩

inductive Env.HardReady
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω : Env) : Prop where
  | shrBorrow : ∀ {π : Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
      α₀ ∈ Alpha →
      HardReady D Δ Γ Alpha Ω
  | virtualMutLoan : ∀ {π : Path} {α₀ α : Lifetime}
      {v : Value} {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs) →
      α₀ ∈ Alpha →
      v.NoHardPending Alpha →
      HardReady D Δ Γ Alpha Ω
  | mutBorrow : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p : BC.Value} {v : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v) →
      α₀ ∈ Alpha →
      (∀ {π_l : Path} {vis : Bool} {α_l : Lifetime}
        {τ_f : BC.Value} {τs : List BC.Value},
        EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
        HasType D Δ (Γ.killSet Alpha) ∅ v τ_f) →
      HardReady D Δ Γ Alpha Ω
  /-- A *hard* cyclic mutable loan — one whose current lifetime is in `Α`. It
      stores no value and has no initial lifetime, so `ReorgEnd-CyclicMutableLoan`
      ends it in a single simple step. -/
  | cyclicMutLoan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π (.cyclicMutLoan vis ℓ α τ_f τs) →
      BC.LftMem α Alpha →
      HardReady D Δ Γ Alpha Ω

private theorem Env.ReorgInvariant.ready_of_hardMutBorrowSet {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hne : (Ω.hardMutBorrowSetFor Alpha).Nonempty) :
    Env.HardReady D Δ Γ Alpha Ω := by
  /- **No scheduling.**  Recursive ADTs make the borrow graph cyclic, so there
     is no acyclicity to search a leaf in. Any element of the nonempty set is
     taken instead: `Env.ReorgInvariant.end_mutBorrow` does not demand that the
     retained value be free of hard obligations, so *every* hard mutable borrow
     is ready, and progress comes from the cardinality of `Env.hardCount`
     alone. -/
  obtain ⟨ℓ, hℓ⟩ := hne
  obtain ⟨π, α₀, α, τ_p, v, hborrow, hα₀⟩ :=
    Env.mem_hardMutBorrowSetFor.mp hℓ
  exact .mutBorrow hborrow hα₀ (fun hloan =>
    hinv.pending_mutBorrow_hasFutureType hborrow hα₀ hloan)

private theorem Env.ReorgInvariant.exists_hardReady {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hpos : 0 < Ω.hardCount Alpha) :
    Env.HardReady D Δ Γ Alpha Ω := by
  by_cases hne : (Ω.hardMutBorrowSetFor Alpha).Nonempty
  · exact hinv.ready_of_hardMutBorrowSet hne
  · obtain ⟨π, r, hread, hhead, hinner⟩ :=
      Env.hardCount_pos_ready_read hpos
    cases hhead with
    | @mutLoanFixed vis' ℓ' α'₀ α' τ'_f τs' hr hfixed =>
        subst hr
        obtain ⟨π_b, β, τ_p, v, hborrow, hdisj, hα₀⟩ :=
          hinv.pending_mutLoan_borrow hread (Or.inl hfixed)
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π_b, α'₀, β, τ_p, v, hborrow, hα₀⟩⟩).elim
    | @mutLoanCurrent vis' ℓ' α'₀ α' τ'_f τs' hr hcurrent =>
        subst hr
        obtain ⟨π_b, β, τ_p, v, hborrow, hdisj, hα₀⟩ :=
          hinv.pending_mutLoan_borrow hread (Or.inr hcurrent)
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π_b, α'₀, β, τ_p, v, hborrow, hα₀⟩⟩).elim
    | @mutBorrow ℓ' α'₀ α' τ'_p v' hr hfixed =>
        subst hr
        exact (hne ⟨ℓ', Env.mem_hardMutBorrowSetFor.mpr
          ⟨π, α'₀, α', τ'_p, v', hread, hfixed⟩⟩).elim
    | @virtualMutLoanFixed α'₀ α' v' τ'_f τs' hr hfixed =>
        subst hr
        exact .virtualMutLoan hread hfixed hinner
    | @virtualMutLoanCurrent α'₀ α' v' τ'_f τs' hr hcurrent =>
        subst hr
        have hvalid := hinv.allValid.read hread
        have hfixed : α'₀ ∈ Alpha := by
          by_contra hnot
          have hlive : BC.LftLive (Γ.killSet Alpha) α'₀ :=
            ⟨hvalid.1, hnot⟩
          have hle :=
            (Env.wellFormed_read_at
              hinv.wellFormed.bindingsWf hread).2.1
          have hlive' :=
            (BC.IsEndableLftGroup.killSet_wellFormed
              hinv.group hinv.lftCtxWf).2 α'₀ α' hlive hle
          exact hlive'.2 hcurrent
        exact .virtualMutLoan hread hfixed hinner
    | @shrBorrow ℓ' P' α'₀ τ'₀ α' τ' hr hfixed =>
        subst hr
        exact .shrBorrow hread hfixed
    | cyclicMutLoan hr hmem =>
        subst hr
        exact .cyclicMutLoan hread hmem

private theorem Env.HardReady.perform {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hready : Env.HardReady D Δ Γ Alpha Ω)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow Alpha) :
    ∃ Ω',
      ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow Alpha ∧
      Ω'.hardCount Alpha < Ω.hardCount Alpha ∧
      BC.Env.EndLifetimes D Alpha Ω'.toBC Ω'_r := by
  cases hready with
  | shrBorrow hread hα₀ =>
      exact (hnosb hread hα₀).elim
  | virtualMutLoan hread hα₀ hhard =>
      obtain ⟨Ω', v, α, hsteps, hread',
          hvalid, hnone, hlt, htarget, hinv', hnosb'⟩ :=
        hinv.end_virtualMutLoan hread hα₀ hhard hnosb
      exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩
  | mutBorrow hread hα₀ hfuture =>
      rcases hinv.end_mutBorrow hread hα₀ hfuture hnosb with
        ⟨π_l, Ω', v, α, τ_p, τ_c,
          hsteps, hborrow, hloan, hvalid, hlt,
          htarget, hinv', hnosb'⟩ |
        ⟨Ω', ℓ, τ_p, τ_c, v_c,
          hsteps, hborrow, hvalid, hlt, htarget, hinv', hnosb'⟩
      · exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩
      · exact ⟨Ω', hsteps, hinv', hnosb', hlt, htarget⟩
  | @cyclicMutLoan π vis ℓ α τ_f τs hread hmem =>
      /- ReorgEnd-CyclicMutableLoan: a single `DirectSimpleEnd` step drops the
         loan's current lifetime to `∅`. -/
      have hdead : BC.LftDead (Γ.killSet Alpha) α := by
        cases α with
        | none => simp [BC.LftMem] at hmem
        | some a => exact BC.LftCtx.dead_killSet hmem
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists (new := .cyclicMutLoan vis ℓ none τ_f τs)
      have hstep : DirectSimpleEnd (Γ.killSet Alpha) Alpha Ω Ω' :=
        .cyclicMutLoan hread hmem hdead hwrite
      obtain ⟨hinv', hnosb'⟩ := hinv.preserve_simple hnosb hstep
      obtain ⟨Ω_r, hto, hend⟩ := hinv.bcEnd
      rw [← hto] at hend
      refine ⟨Ω', ReorgEnd.single hstep.toDirect, hinv', hnosb', ?_,
        hstep.endTarget hend⟩
      refine Env.hardCount_write_lt hread hwrite ?_
      cases α with
      | none => simp [BC.LftMem] at hmem
      | some a =>
          change a ∈ Alpha at hmem
          simp only [Value.hardCount, BC.LftMem, hmem, ↓reduceIte]
          omega

theorem Env.ReorgInvariant.runHard {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow Alpha) :
    ∃ Ω',
      ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow Alpha ∧
      Ω'.AllNoHard Alpha := by
  induction hmeasure : Ω.hardCount Alpha using
      Nat.strong_induction_on generalizing Ω with
  | h n ih =>
    by_cases hzero : Ω.hardCount Alpha = 0
    · exact ⟨Ω, .refl, hinv, hnosb,
        Env.hardCount_eq_zero.mp hzero⟩
    · have hpos : 0 < Ω.hardCount Alpha :=
        Nat.pos_of_ne_zero hzero
      have hready := hinv.exists_hardReady hpos
      obtain ⟨Ω₁, hsteps, hinv₁, hnosb₁,
          hlt, htarget⟩ :=
        hready.perform hinv hnosb
      obtain ⟨Ω', hrest, hinv', hnosb', hhard'⟩ :=
        ih (Ω₁.hardCount Alpha) (by omega)
          hinv₁ hnosb₁ rfl
      exact ⟨Ω', hsteps.trans hrest,
        hinv', hnosb', hhard'⟩

end BorrowCheck.LLBCA

end
