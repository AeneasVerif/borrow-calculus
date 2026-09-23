module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorViewFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WritePullback
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorInitial

@[expose] public section

namespace BorrowCheck.BC

open LLBCA (BCValueAllFrozenDeep)

open Classical in
noncomputable def accessFields (kind : Nat) (Γ : LftCtx) :
    Value → Option (Option Lifetime × List Value)
  | .box v => if kind = 0 then some (none, [v]) else none
  | .tuple vs => if kind = 1 then some (none, vs) else none
  | .mutBorrow α _ v =>
      if kind = 2 then if LftDead Γ α then none else some (α, [v]) else none
  | .shrBorrow α v =>
      if kind = 3 then if LftDead Γ α then none else some (α, [v]) else none
  | .mutLoan α v => if LftDead Γ α then accessFields kind Γ v else none
  | .shrLoan _ v => accessFields kind Γ v
  | _ => none

abbrev AccessFieldsBelow (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (xs ys : Option (Option Lifetime × List Value)) : Prop :=
  ∀ β bs, ys = some (β, bs) →
    ∃ α as, xs = some (α, as) ∧ LftGe Γ α β ∧ List.Forall₂ (SharedSubtype D Δ Γ) as bs

private theorem accessFieldsBelow_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {xs ys : Option (Option Lifetime × List Value)} (he : ys = none) :
    AccessFieldsBelow D Δ Γ xs ys := by
  intro β bs hb
  rw [he] at hb
  cases hb

private theorem accessFieldsBelow_refl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (xs : Option (Option Lifetime × List Value)) : AccessFieldsBelow D Δ Γ xs xs := by
  intro β bs hb
  exact ⟨β, bs, hb, .refl rfl, SharedSubtype.list_refl bs⟩

private theorem accessFieldsBelow_some {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α β : Option Lifetime} {as bs : List Value}
    (hl : LftGe Γ α β) (hs : List.Forall₂ (SharedSubtype D Δ Γ) as bs) :
    AccessFieldsBelow D Δ Γ (some (α, as)) (some (β, bs)) := by
  intro γ cs hc
  cases Option.some.inj hc
  exact ⟨α, as, rfl, hl, hs⟩

private theorem accessFieldsBelow_trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {xs ys zs : Option (Option Lifetime × List Value)}
    (h : AccessFieldsBelow D Δ Γ xs ys) (h' : AccessFieldsBelow D Δ Γ ys zs) :
    AccessFieldsBelow D Δ Γ xs zs := by
  intro γ cs hc
  obtain ⟨β, bs, hb, hbc, hbs⟩ := h' γ cs hc
  obtain ⟨α, as, ha, hab, has⟩ := h β bs hb
  exact ⟨α, as, ha, LftLe.trans hbc hab, SharedSubtype.list_trans has hbs⟩

theorem SharedSubtype.preserves_accessFields
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    (h : SharedSubtype D Δ Γ v w) :
    ∀ kind, AccessFieldsBelow D Δ Γ (accessFields kind Γ v) (accessFields kind Γ w) := by
  classical
  apply SharedSubtype.rec (t := h)
    (motive_1 := fun Γ v w _ =>
      ∀ kind, AccessFieldsBelow D Δ Γ (accessFields kind Γ v) (accessFields kind Γ w))
    (motive_2 := fun _ _ _ _ _ => True)
  case refl =>
      intro Γ v w he kind
      subst he
      exact accessFieldsBelow_refl _
  case transRule =>
      intro Γ v u w h₀ h₁ ih₀ ih₁ kind
      exact accessFieldsBelow_trans (ih₀ kind) (ih₁ kind)
  case mutBorrow =>
      intro Γ v w α β p p' a b he₀ he₁ hl hp hs ih kind
      subst he₀; subst he₁
      by_cases hk : kind = 2
      · subst kind
        by_cases hd : LftDead Γ β
        · exact accessFieldsBelow_none (by simp only [accessFields, ↓reduceIte, if_pos hd])
        · have hdα : ¬ LftDead Γ α := fun h => hd (LftDead.leDead h hl)
          simpa only [accessFields, ↓reduceIte, if_neg hd, if_neg hdα] using
            accessFieldsBelow_some hl (List.Forall₂.cons hs .nil)
      · exact accessFieldsBelow_none (by simp only [accessFields, if_neg hk])
  case shrBorrow =>
      intro Γ v w α β a b he₀ he₁ hl hs ih kind
      subst he₀; subst he₁
      by_cases hk : kind = 3
      · subst kind
        by_cases hd : LftDead Γ β
        · exact accessFieldsBelow_none (by simp only [accessFields, ↓reduceIte, if_pos hd])
        · have hdα : ¬ LftDead Γ α := fun h => hd (LftDead.leDead h hl)
          simpa only [accessFields, ↓reduceIte, if_neg hd, if_neg hdα] using
            accessFieldsBelow_some hl (List.Forall₂.cons hs .nil)
      · exact accessFieldsBelow_none (by simp only [accessFields, if_neg hk])
  case mutLoan =>
      intro Γ v w α β a b he₀ he₁ hl hs ih kind
      subst he₀; subst he₁
      by_cases hd : LftDead Γ β
      · have hdα := LftDead.leDead hd hl
        simpa only [accessFields, if_pos hd, if_pos hdα] using ih kind
      · exact accessFieldsBelow_none (by simp only [accessFields, if_neg hd])
  case shrLoan =>
      intro Γ v w α β a b he₀ he₁ hs ih kind
      simpa only [he₀, he₁, accessFields] using ih kind
  case box =>
      intro Γ v w a b he₀ he₁ hs ih kind
      subst he₀; subst he₁
      by_cases hk : kind = 0
      · simpa only [accessFields, if_pos hk] using
          accessFieldsBelow_some (α := none) (β := none) (LftLe.refl rfl)
            (List.Forall₂.cons hs .nil)
      · exact accessFieldsBelow_none (by simp only [accessFields, if_neg hk])
  case tuple =>
      intro Γ v w as bs he₀ he₁ hn hs ih kind
      subst he₀; subst he₁
      by_cases hk : kind = 1
      · simpa only [accessFields, if_pos hk] using
          accessFieldsBelow_some (α := none) (β := none) (LftLe.refl rfl)
            (SharedSubtype.list_of_get hn hs)
      · exact accessFieldsBelow_none (by simp only [accessFields, if_neg hk])
  case bot =>
      intro Γ v w a b he₀ he₁ hs kind
      exact accessFieldsBelow_none (by simp only [he₁, accessFields])
  case mutBorrowDeadRight =>
      intro Γ v w α p a he hd hs kind
      exact accessFieldsBelow_none (by simp only [he, accessFields, if_pos hd, ite_self])
  case shrBorrowDeadRight =>
      intro Γ v w α a he hd hs kind
      exact accessFieldsBelow_none (by simp only [he, accessFields, if_pos hd, ite_self])
  case mutLoanDeadLeft =>
      intro Γ v w α a b he₀ he₁ hd hs ih kind
      simpa only [he₀, he₁, accessFields, if_pos hd] using ih kind
  case shrLoanLeft =>
      intro Γ v w α a b he₀ he₁ hs ih kind
      simpa only [he₀, he₁, accessFields] using ih kind
  case mutLoanRight =>
      intro Γ v w α a b he₀ he₁ hs ih kind
      subst he₀; subst he₁
      by_cases hd : LftDead Γ α
      · simpa only [accessFields, if_pos hd, LftCtx.kill_eq_of_dead hd] using ih kind
      · exact accessFieldsBelow_none (by simp only [accessFields, if_neg hd])
  case shrLoanRight =>
      intro Γ v w α a b he₀ he₁ hs ih kind
      simpa only [he₀, he₁, accessFields] using ih kind
  case adt =>
      intro Γ v w U Ud as bs ts us he₀ he₁ hd hnα hl hnτ ht ih kind
      exact accessFieldsBelow_none (by simp only [he₁, accessFields])
  case cons =>
      intro Γ v w U n ts us as bs he₀ he₁ hnτ ht hn hs ih kind
      exact accessFieldsBelow_none (by simp only [he₁, accessFields])
  case consAdt =>
      intro Γ v w U Ud n bs ts us as fs he₀ he₁ hd hnα hnτ ht hn hf hlen hs ih kind
      exact accessFieldsBelow_none (by simp only [he₁, accessFields])
  case adtStruct =>
      intro Γ v w U Ud as ts us bs fs he₀ he₁ hd hnα hone hnτ ht hf hlen hs ih kind
      exact accessFieldsBelow_none (by simp only [he₁, accessFields])
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

theorem SharedSubtype.mutLoan_dead_of_fields
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α β : Option Lifetime}
    {source current : Value} {kind : Nat} {fields : List Value}
    (hs : SharedSubtype D Δ Γ (.mutLoan α source) current)
    (ho : accessFields kind Γ current = some (β, fields)) : LftDead Γ α := by
  obtain ⟨γ, fs, hf, _, _⟩ := hs.preserves_accessFields kind β fields ho
  by_cases hd : LftDead Γ α
  · exact hd
  · simp only [accessFields, if_neg hd, reduceCtorEq] at hf

private theorem Access.mutLoan_source_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {current inner : Value} {α : Option Lifetime} {Q : Projs} {Pi : PathElems}
    {T : String} {αs : List (Option Lifetime)} {τs : List Value}
    (ha : Access Γ current Q .immut (.adt T αs τs) Pi)
    (hl : current.AllValidLifetimes Γ)
    (hs : SharedSubtype D Δ Γ (.mutLoan α inner) current) : LftDead Γ α := by
  cases ha with
  | base hQ ht hPi =>
      subst_vars
      exact hs.mutLoan_adt_dead
  | derefBox hv hQ hPi ha =>
      subst_vars
      exact hs.mutLoan_dead_of_fields (kind := 0) (by simp only [accessFields, ↓reduceIte]; rfl)
  | derefMutBorrow hv hQ hPi hk ha =>
      subst_vars
      have hn : ¬ LftDead Γ _ := fun hd => hd.not_live hl.1
      exact hs.mutLoan_dead_of_fields (kind := 2)
        (by simp only [accessFields, ↓reduceIte, if_neg hn]; rfl)
  | derefSharedBorrow hv hQ hPi hk ha =>
      subst_vars
      have hn : ¬ LftDead Γ _ := fun hd => hd.not_live hl.1
      exact hs.mutLoan_dead_of_fields (kind := 3)
        (by simp only [accessFields, ↓reduceIte, if_neg hn]; rfl)
  | enterMutableLoan hv hd hQ hPi ha =>
      subst_vars
      exact ha.mutLoan_source_dead hl.2 (.transRule hs (.mutLoanDeadLeft rfl rfl hd (.refl rfl)))
  | enterSharedLoan hv hk hQ hPi ha =>
      subst_vars
      exact ha.mutLoan_source_dead hl.2 (.transRule hs (.shrLoanLeft rfl rfl (.refl rfl)))
  | fieldTuple hv hget hQ hPi ha =>
      subst_vars
      exact hs.mutLoan_dead_of_fields (kind := 1) (by simp only [accessFields, ↓reduceIte]; rfl)
  | fieldCons hv hget hQ hPi ha =>
      subst_vars
      exact hs.mutLoan_cons_dead
termination_by sizeOf current
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

/-- An access through an equivalent expansion of the initial type. Its path
    belongs to that expansion, not to the current type's access. -/
def InitialAccess (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (τ₀ current : Value) (Q : Projs) (Pi_current : PathElems) (target : Value) : Prop :=
  ∃ expanded leaf Pi,
    SharedSubtype D Δ Γ expanded τ₀ ∧ SharedSubtype D Δ Γ τ₀ expanded ∧
    Access Γ expanded Q .immut leaf Pi ∧ SharedSubtype D Δ Γ leaf target ∧
    (∀ Γ', τ₀.AllValidLifetimes Γ' → expanded.AllValidLifetimes Γ') ∧
    (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' expanded) ∧
    WriteRelated D Δ Γ expanded Pi current Pi_current ∧
    (τ₀.AllValidLifetimes Γ → ConstructorRefines D τ₀ expanded)

private theorem InitialAccess.refl
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ target : Value} {Q : Projs} {Pi : PathElems}
    (ha : Access Γ σ Q .immut target Pi) : InitialAccess D Δ Γ σ σ Q Pi target :=
  ⟨σ, target, Pi, .refl rfl, .refl rfl, ha, .refl rfl,
    fun Γ' h => (show σ.AllValidLifetimes Γ' from h),
    fun Γ' h => (show BCValueAllFrozenDeep Γ' σ from h), WriteRelated.refl σ Pi,
    by intro hl; exact ConstructorRefines.refl D σ⟩

private theorem InitialAccess.base
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {σ target : Value}
    (hs : SharedSubtype D Δ Γ σ target) : InitialAccess D Δ Γ σ target [] [] target :=
  ⟨σ, σ, [], .refl rfl, .refl rfl, .base rfl rfl rfl, hs,
    fun Γ' h => (show σ.AllValidLifetimes Γ' from h),
    fun Γ' h => (show BCValueAllFrozenDeep Γ' σ from h), WriteRelated.base σ target,
    by intro hl; exact ConstructorRefines.refl D σ⟩

private theorem InitialAccess.box
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Value} {Q : Projs} {Pi_current : PathElems}
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ (.box σ) (.box current) (.deref :: Q)
      (.deref :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  have hc (hal : (Value.box σ).AllValidLifetimes Γ) :
      ConstructorRefines D (.box σ) (.box e) := by
    rw [ConstructorRefines]
    exact hctor hal
  refine ⟨.box e, leaf, .deref :: Pi, .box rfl rfl hb, .box rfl rfl hr,
    .derefBox rfl rfl rfl ha, hs, hl, ?_, hw.box, hc⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact hf Γ' h

private theorem InitialAccess.mutBorrow
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target promise promise' : Value} {α : Lifetime} {β : Option Lifetime}
    {Q : Projs} {Pi_current : PathElems}
    (hle : LftGe Γ (some α) β) (hc : Compat D promise promise')
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ (.mutBorrow (some α) promise σ) (.mutBorrow β promise' current)
      (.deref :: Q) (.deref :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  have hctor' (hal : (Value.mutBorrow (some α) promise σ).AllValidLifetimes Γ) :
      ConstructorRefines D (.mutBorrow (some α) promise σ) (.mutBorrow (some α) promise e) := by
    rw [ConstructorRefines]
    exact ⟨rfl, rfl, hctor hal.2.2⟩
  refine ⟨.mutBorrow (some α) promise e, leaf, .deref :: Pi,
    .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hb,
    .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hr,
    .derefMutBorrow rfl rfl rfl (.inr (.inl rfl)) ha, hs,
    fun Γ' h => ⟨h.1, h.2.1, hl Γ' h.2.2⟩, ?_, hw.mutBorrow hle hc, hctor'⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact ⟨h.1, h.2.1, hf Γ' h.2.2⟩

private theorem InitialAccess.shrBorrow
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Value} {α : Lifetime} {β : Option Lifetime}
    {Q : Projs} {Pi_current : PathElems} (hle : LftGe Γ (some α) β)
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ (.shrBorrow (some α) σ) (.shrBorrow β current)
      (.deref :: Q) (.deref :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  have hctor' (hal : (Value.shrBorrow (some α) σ).AllValidLifetimes Γ) :
      ConstructorRefines D (.shrBorrow (some α) σ) (.shrBorrow (some α) e) := by
    rw [ConstructorRefines]
    exact ⟨rfl, hctor hal.2⟩
  refine ⟨.shrBorrow (some α) e, leaf, .deref :: Pi,
    .shrBorrow rfl rfl (.refl rfl) hb, .shrBorrow rfl rfl (.refl rfl) hr,
    .derefSharedBorrow rfl rfl rfl (.inl rfl) ha, hs,
    fun Γ' h => ⟨h.1, hl Γ' h.2⟩, ?_, hw.shrBorrow hle, hctor'⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact ⟨h.1, hf Γ' h.2⟩

private theorem InitialAccess.mutLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Value} {α : Option Lifetime} {Q : Projs} {Pi_current : PathElems}
    (hd : LftDead Γ α)
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ (.mutLoan α σ) current Q Pi_current target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  have hctor' (hal : (Value.mutLoan α σ).AllValidLifetimes Γ) :
      ConstructorRefines D (.mutLoan α σ) (.mutLoan α e) :=
    (hctor hal.2).mutLoan hd hal
  refine ⟨.mutLoan α e, leaf, .loan :: Pi,
    .mutLoan rfl rfl (.refl rfl) hb, .mutLoan rfl rfl (.refl rfl) hr,
    .enterMutableLoan rfl hd rfl rfl ha, hs,
    fun Γ' h => ⟨h.1, hl Γ' h.2⟩, ?_, hw.source_mutLoan hd, hctor'⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact ⟨h.1, hf Γ' h.2⟩

private theorem InitialAccess.shrLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Value} {α : Option Lifetime} {Q : Projs} {Pi_current : PathElems}
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ (.shrLoan α σ) current Q Pi_current target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  have hctor' (hal : (Value.shrLoan α σ).AllValidLifetimes Γ) :
      ConstructorRefines D (.shrLoan α σ) (.shrLoan α e) := by
    rw [ConstructorRefines]
    exact ⟨rfl, hctor hal.2⟩
  refine ⟨.shrLoan α e, leaf, .loan :: Pi,
    .shrLoan rfl rfl hb, .shrLoan rfl rfl hr,
    .enterSharedLoan rfl (by decide) rfl rfl ha, hs,
    fun Γ' h => ⟨h.1, hl Γ' h.2⟩, ?_, hw.source_shrLoan, hctor'⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact ⟨h.1, hf Γ' h.2⟩

private theorem InitialAccess.target_mutLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Value} {α : Option Lifetime} {Q : Projs} {Pi_current : PathElems}
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ σ (.mutLoan α current) Q (.loan :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  exact ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw.target_mutLoan, hctor⟩

private theorem InitialAccess.target_shrLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Value} {α : Option Lifetime} {Q : Projs} {Pi_current : PathElems}
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ σ (.shrLoan α current) Q (.loan :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  exact ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw.target_shrLoan, hctor⟩

private theorem live_get {Γ : LftCtx} {vs : List Value}
    (h : Values.AllValidLifetimes Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].AllValidLifetimes Γ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Values.AllValidLifetimes.getElem {Γ : LftCtx} {vs : List Value}
    (h : Values.AllValidLifetimes Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].AllValidLifetimes Γ := live_get h i hi

private theorem live_set {Γ : LftCtx} {vs : List Value} {v : Value}
    (h : Values.AllValidLifetimes Γ vs) (hv : v.AllValidLifetimes Γ) (i : Nat) :
    Values.AllValidLifetimes Γ (vs.set i v) := by
  induction vs generalizing i with
  | nil => trivial
  | cons w ws ih =>
      cases i with
      | zero => exact ⟨hv, h.2⟩
      | succ i => exact ⟨h.1, ih h.2 i⟩

private theorem frozen_set {Γ : LftCtx} {vs : List Value} {v : Value}
    (h : ∀ t ∈ vs, BCValueAllFrozenDeep Γ t) (hv : BCValueAllFrozenDeep Γ v)
    (i : Nat) : ∀ t ∈ vs.set i v, BCValueAllFrozenDeep Γ t := by
  induction vs generalizing i with
  | nil => simp
  | cons w ws ih =>
      cases i with
      | zero =>
          simpa only [List.set_cons_zero, List.forall_mem_cons] using
            And.intro hv (fun t ht => h t (List.mem_cons_of_mem _ ht))
      | succ i =>
          simpa only [List.set_cons_succ, List.forall_mem_cons] using
            And.intro (h w (List.mem_cons_self ..))
              (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) i)

private theorem shared_set
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {vs : List Value}
    {i : Nat} {e : Value} (hi : i < vs.length)
    (hb : SharedSubtype D Δ Γ e vs[i]) (hr : SharedSubtype D Δ Γ vs[i] e) :
    (∀ j (hj : j < (vs.set i e).length),
      SharedSubtype D Δ Γ (vs.set i e)[j] (vs[j]'(by simpa using hj))) ∧
    (∀ j (hj : j < vs.length),
      SharedSubtype D Δ Γ vs[j] ((vs.set i e)[j]'(by simpa using hj))) := by
  constructor
  · intro j hj
    by_cases heq : j = i
    · subst j; simpa only [List.getElem_set_self] using hb
    · simp only [List.getElem_set, if_neg (Ne.symm heq)]
      exact .refl rfl
  · intro j hj
    by_cases heq : j = i
    · subst j; simpa only [List.getElem_set_self] using hr
    · simp only [List.getElem_set, if_neg (Ne.symm heq)]
      exact .refl rfl

private theorem InitialAccess.tuple
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs ws : List Value} {i : Nat} {target : Value} {Q : Projs} {Pi_current : PathElems}
    (hlen : vs.length = ws.length) (hi : i < vs.length)
    (hfields : ∀ j (hj : j < vs.length), SharedSubtype D Δ Γ vs[j] ws[j])
    (h : InitialAccess D Δ Γ vs[i] (ws[i]'(by omega)) Q Pi_current target) :
    InitialAccess D Δ Γ (.tuple vs) (.tuple ws) (.field i :: Q)
      (.field i :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  have hc (hal : (Value.tuple vs).AllValidLifetimes Γ) :
      ConstructorRefines D (.tuple vs) (.tuple (vs.set i e)) :=
    (hctor (live_get hal i hi)).tuple_set hi
  obtain ⟨hb', hr'⟩ := shared_set hi hb hr
  refine ⟨.tuple (vs.set i e), leaf, .field i :: Pi,
    .tuple rfl rfl (by simp) hb', .tuple rfl rfl (by simp) hr',
    .fieldTuple rfl (by simp [hi]) rfl rfl ha, hs,
    fun Γ' h => live_set h (hl Γ' (live_get h i hi)) i, ?_,
    hw.replace_tuple hlen hi hfields, hc⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact frozen_set h (hf Γ' (h _ (List.getElem_mem hi))) i

private theorem InitialAccess.cons
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {n i : Nat}
    {τs σs vs ws : List Value} {target : Value} {Q : Projs} {Pi_current : PathElems}
    (hlenτ : τs.length = σs.length)
    (hcompat : ∀ j (hj : j < τs.length), Compat D τs[j] σs[j])
    (hlen : vs.length = ws.length) (hi : i < vs.length)
    (hfields : ∀ j (hj : j < vs.length), SharedSubtype D Δ Γ vs[j] ws[j])
    (h : InitialAccess D Δ Γ vs[i] (ws[i]'(by omega)) Q Pi_current target) :
    InitialAccess D Δ Γ (.cons T n τs vs) (.cons T n σs ws)
      (.field i :: Q) (.field i :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  have hc (hal : (Value.cons T n τs vs).AllValidLifetimes Γ) :
      ConstructorRefines D (.cons T n τs vs) (.cons T n τs (vs.set i e)) :=
    (hctor (live_get hal i hi)).cons_set hi
  obtain ⟨hb', hr'⟩ := shared_set hi hb hr
  refine ⟨.cons T n τs (vs.set i e), leaf, .field i :: Pi,
    .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp) hb',
    .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp) hr',
    .fieldCons rfl (by simp [hi]) rfl rfl ha, hs,
    fun Γ' h => live_set h (hl Γ' (live_get h i hi)) i, ?_,
    hw.replace_cons hlenτ hcompat hlen hi hfields, hc⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact frozen_set h (hf Γ' (h _ (List.getElem_mem hi))) i

private theorem InitialAccess.equiv_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ source current target : Value} {Q : Projs} {Pi_current : PathElems}
    (hD : D.WellFormed) (hw : σ.WellFormed D Δ)
    (hb : SharedSubtype D Δ Γ σ source) (hr : SharedSubtype D Δ Γ source σ)
    (hl : ∀ Γ', source.AllValidLifetimes Γ' → σ.AllValidLifetimes Γ')
    (hf : ∀ Γ', BCValueAllFrozenDeep Γ' source → BCValueAllFrozenDeep Γ' σ)
    (hc : ConstructorRefines D source σ)
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ source current Q Pi_current target := by
  obtain ⟨e, leaf, Pi, hb', hr', ha, hs, hl', hf', hwrite, hctor⟩ := h
  have hew := (hr'.wellFormed_iff hD).mp hw
  have hsource := (hb.wellFormed_iff hD).mp hw
  exact ⟨e, leaf, Pi, .trans hD hew hb' hb, .trans hD hsource hr hr', ha, hs,
    fun Γ' h => hl' Γ' (hl Γ' h), fun Γ' h => hf' Γ' (hf Γ' h), hwrite,
    fun hal => hc.trans (hctor (hl Γ hal))⟩

private theorem struct_equiv
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hT : D.HasTypeDecl T T_d) (hn : T_d.constructors.length = 1)
    (hlenα : αs.length = T_d.lifetimes.length) :
    SharedSubtype D Δ Γ (.cons T 0 τs (T_d.fieldTypes 0 αs τs)) (.adt T αs τs) ∧
    SharedSubtype D Δ Γ (.adt T αs τs) (.cons T 0 τs (T_d.fieldTypes 0 αs τs)) := by
  exact ⟨.consAdt rfl rfl hT hlenα rfl (fun _ _ => .refl rfl) (by omega) rfl rfl
      (fun i hi => .refl rfl),
    .adtStruct rfl rfl hT hlenα hn rfl (fun _ _ => .refl rfl) rfl rfl (fun i hi => .refl rfl)⟩

private theorem InitialAccess.struct
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs σs ws : List Value} {i : Nat}
    {target : Value} {Q : Projs} {Pi_current : PathElems}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d) (hn : T_d.constructors.length = 1)
    (hw : (Value.adt T αs τs).WellFormed D Δ)
    (hlenτ : τs.length = σs.length)
    (hcompat : ∀ j (hj : j < τs.length), Compat D τs[j] σs[j])
    (hlen : (T_d.fieldTypes 0 αs τs).length = ws.length)
    (hi : i < (T_d.fieldTypes 0 αs τs).length)
    (hfields : ∀ j (hj : j < (T_d.fieldTypes 0 αs τs).length),
      SharedSubtype D Δ Γ (T_d.fieldTypes 0 αs τs)[j] ws[j])
    (h : InitialAccess D Δ Γ (T_d.fieldTypes 0 αs τs)[i] (ws[i]'(by omega))
      Q Pi_current target) :
    InitialAccess D Δ Γ (.adt T αs τs) (.cons T 0 σs ws)
      (.field i :: Q) (.field i :: Pi_current) target := by
  have hlenα : αs.length = T_d.lifetimes.length := by
    obtain ⟨⟨Td, hd, ha, _⟩, _⟩ := Value.WellFormed.adt_iff.mp hw
    obtain rfl := hT.unique hd
    exact ha.symm
  obtain ⟨hb, hr⟩ := struct_equiv (Δ := Δ) (Γ := Γ) hT hn hlenα
  have hwe := (hr.wellFormed_iff hD).mp hw
  obtain ⟨hb', ht', hl⟩ :=
    (SharedSubtype.refl rfl).constructor_common_refinement_of_subtype
      (Γ := Γ) (c := 0) hD hT (by omega) hw
  exact (InitialAccess.cons hlenτ hcompat hlen hi hfields h).equiv_source hD hwe hb hr hl
    (fun Γ' h => h.constructor hD hT (by omega) hw)
    (ConstructorRefines.fold hT (by omega))

private theorem InitialAccess.of_adt
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Value}
    {T U : String} {αs βs : List (Option Lifetime)} {τs σs : List Value}
    {Q : Projs} {Pi : PathElems}
    (hs : SharedSubtype D Δ Γ source (.adt T αs τs))
    (ha : Access Γ (.adt T αs τs) Q .immut (.adt U βs σs) Pi) :
    InitialAccess D Δ Γ source (.adt T αs τs) Q Pi (.adt U βs σs) := by
  cases ha with
  | base hQ ht hPi => subst Q; subst Pi; rw [ht]; exact .base hs
  | derefBox hv hQ hPi ha | derefMutBorrow hv hQ hPi hk ha
  | derefSharedBorrow hv hQ hPi hk ha | enterMutableLoan hv hd hQ hPi ha
  | enterSharedLoan hv hk hQ hPi ha | fieldTuple hv hi hQ hPi ha
  | fieldCons hv hi hQ hPi ha => cases hv

/-- Pull an immutable ADT access back through initial-to-current shared
    subtyping. Folded structs expand at the INITIAL header's own arguments.
    The resulting initial-side path is constructed, not assumed equal to the
    current path; lifetime and deep-frozen support remain initial-relative.
    Paired writes at those two paths preserve every supplied shared bound
    between their replacement leaves. -/
theorem SharedSubtype.initial_access
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source current : Value} {Q : Projs} {Pi : PathElems}
    {T : String} {αs : List (Option Lifetime)} {τs : List Value}
    (hD : D.WellFormed)
    (hw : source.WellFormed D Δ) (hl : current.AllValidLifetimes Γ)
    (hs : SharedSubtype D Δ Γ source current)
    (ha : Access Γ current Q .immut (.adt T αs τs) Pi) :
    InitialAccess D Δ Γ source current Q Pi (.adt T αs τs) := by
  classical
  by_cases hmut : ∃ α v, source = .mutLoan α v
  · obtain ⟨α, v, rfl⟩ := hmut
    have hd := ha.mutLoan_source_dead hl hs
    have hi := SharedSubtype.transRule (SharedSubtype.mutLoanRight rfl rfl (.refl rfl)) hs
    exact (hi.initial_access hD (Value.WellFormed.mutLoan_iff.mp hw) hl ha).mutLoan hd
  by_cases hshr : ∃ α v, source = .shrLoan α v
  · obtain ⟨α, v, rfl⟩ := hshr
    have hi := SharedSubtype.transRule (SharedSubtype.shrLoanRight rfl rfl (.refl rfl)) hs
    exact (hi.initial_access hD (Value.WellFormed.shrLoan_iff.mp hw) hl ha).shrLoan
  have hnotMut : ∀ α v, source ≠ .mutLoan α v := fun α v he => hmut ⟨α, v, he⟩
  have hnotShr : ∀ α v, source ≠ .shrLoan α v := fun α v he => hshr ⟨α, v, he⟩
  have hwCurrent := (hs.wellFormed_iff hD).mp hw
  cases ha with
  | base hQ ht hPi =>
      subst_vars
      exact .base hs
  | enterMutableLoan hv hd hQ hPi ha =>
      subst current; subst Q; subst Pi
      have hi := SharedSubtype.transRule hs (SharedSubtype.mutLoanDeadLeft rfl rfl hd (.refl rfl))
      exact (hi.initial_access hD hw hl.2 ha).target_mutLoan
  | enterSharedLoan hv hk hQ hPi ha =>
      subst current; subst Q; subst Pi
      have hi := SharedSubtype.transRule hs (SharedSubtype.shrLoanLeft rfl rfl (.refl rfl))
      exact (hi.initial_access hD hw hl.2 ha).target_shrLoan
  | derefBox hv hQ hPi ha =>
      subst current; subst Q; subst Pi
      simp only [Value.AllValidLifetimes] at hl
      obtain ⟨life, fields, hobs, hge, hfs⟩ :=
        hs.preserves_accessFields 0 none [_] (by simp only [accessFields, ↓reduceIte]; rfl)
      cases source with
      | box v =>
          simp only [accessFields, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hobs
          rcases hobs with ⟨rfl, rfl⟩
          cases hfs with
          | cons hinner htail =>
              exact (hinner.initial_access hD (Value.WellFormed.box_iff.mp hw) hl ha).box
      | mutLoan α v => exact (hnotMut α v rfl).elim
      | shrLoan α v => exact (hnotShr α v rfl).elim
      | lit | var | tuple | adt | cons | mutBorrow | shrBorrow | bot =>
          simp [accessFields] at hobs
  | derefMutBorrow hv hQ hPi hk ha =>
      subst current; subst Q; subst Pi
      have hn : ¬ LftDead Γ _ := fun hd => hd.not_live hl.1
      obtain ⟨life, fields, hobs, hge, hfs⟩ :=
        hs.preserves_accessFields 2 _ [_]
          (by simp only [accessFields, ↓reduceIte, if_neg hn]; rfl)
      cases source with
      | mutBorrow α promise v =>
          by_cases hd : LftDead Γ α
          · simp only [accessFields, ↓reduceIte, if_pos hd, reduceCtorEq] at hobs
          simp only [accessFields, ↓reduceIte, if_neg hd, Option.some.injEq, Prod.mk.injEq] at hobs
          rcases hobs with ⟨rfl, rfl⟩
          cases hfs with
          | cons hinner htail =>
              have hp := ((Value.WellFormed.mutBorrow_iff.mp hw).1.trans
                (hinner.toCompat hD (Value.WellFormed.mutBorrow_iff.mp hw).2.2)).trans
                (Value.WellFormed.mutBorrow_iff.mp hwCurrent).1.symm
              cases α with
              | none => exact (hd LftDead.empty).elim
              | some α =>
                  exact (hinner.initial_access hD
                    (Value.WellFormed.mutBorrow_iff.mp hw).2.2 hl.2.2 ha).mutBorrow hge hp
      | mutLoan α v => exact (hnotMut α v rfl).elim
      | shrLoan α v => exact (hnotShr α v rfl).elim
      | lit | var | tuple | adt | cons | box | shrBorrow | bot =>
          simp [accessFields] at hobs
  | derefSharedBorrow hv hQ hPi hk ha =>
      subst current; subst Q; subst Pi
      have hn : ¬ LftDead Γ _ := fun hd => hd.not_live hl.1
      obtain ⟨life, fields, hobs, hge, hfs⟩ :=
        hs.preserves_accessFields 3 _ [_]
          (by simp only [accessFields, ↓reduceIte, if_neg hn]; rfl)
      cases source with
      | shrBorrow α v =>
          by_cases hd : LftDead Γ α
          · simp only [accessFields, ↓reduceIte, if_pos hd, reduceCtorEq] at hobs
          simp only [accessFields, ↓reduceIte, if_neg hd, Option.some.injEq, Prod.mk.injEq] at hobs
          rcases hobs with ⟨rfl, rfl⟩
          cases hfs with
          | cons hinner htail =>
              cases α with
              | none => exact (hd LftDead.empty).elim
              | some α =>
                  exact (hinner.initial_access hD
                    (Value.WellFormed.shrBorrow_iff.mp hw) hl.2 ha).shrBorrow hge
      | mutLoan α v => exact (hnotMut α v rfl).elim
      | shrLoan α v => exact (hnotShr α v rfl).elim
      | lit | var | tuple | adt | cons | box | mutBorrow | bot =>
          simp [accessFields] at hobs
  | fieldTuple hv hget hQ hPi ha =>
      subst current; subst Q; subst Pi
      obtain ⟨life, fields, hobs, hge, hfs⟩ :=
        hs.preserves_accessFields 1 none _ (by simp only [accessFields, ↓reduceIte]; rfl)
      cases source with
      | tuple vs =>
          simp only [accessFields, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hobs
          rcases hobs with ⟨rfl, rfl⟩
          obtain ⟨hi', heq⟩ := List.getElem?_eq_some_iff.mp hget
          have hlen := hfs.length_eq
          have hi := hi'
          rw [← hlen] at hi
          rw [← heq] at ha
          have hsub := hfs.get hi hi'
          have hfw := (Value.WellFormed.tuple_iff.mp hw) _ (List.getElem_mem hi)
          exact (hsub.initial_access hD hfw (live_get hl _ hi') ha).tuple hlen hi
            (fun j hj => hfs.get hj (by omega))
      | mutLoan α v => exact (hnotMut α v rfl).elim
      | shrLoan α v => exact (hnotShr α v rfl).elim
      | lit | var | box | adt | cons | mutBorrow | shrBorrow | bot =>
          simp [accessFields] at hobs
  | fieldCons hv hget hQ hPi ha =>
      subst current; subst Q; subst Pi
      rcases hs.cons_source_head hnotMut hnotShr with ⟨U, as, us, rfl⟩ | ⟨U, m, us, vs, rfl⟩
      · obtain ⟨rfl, Td, hd, hone, hn0, hargs, hfs⟩ := hs.folded_cons_components hD hw
        subst hn0
        obtain ⟨hi', heq⟩ := List.getElem?_eq_some_iff.mp hget
        have hlen := hfs.length_eq
        have hi := hi'
        rw [← hlen] at hi
        rw [← heq] at ha
        have hsub := hfs.get hi hi'
        have hfw := TypeDecl.fieldTypes_wellFormed hD hd hw _ hi
        exact (hsub.initial_access hD hfw (live_get hl _ hi') ha).struct
          hD hd hone hw hargs.length_eq
          (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj))
          hlen hi (fun j hj => hfs.get hj (by omega))
      · obtain ⟨rfl, rfl, hargs, hfs⟩ := hs.cons_components hD hw
        obtain ⟨hi', heq⟩ := List.getElem?_eq_some_iff.mp hget
        have hlen := hfs.length_eq
        have hi := hi'
        rw [← hlen] at hi
        rw [← heq] at ha
        have hsub := hfs.get hi hi'
        have hfw := (Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hi)
        exact (hsub.initial_access hD hfw (live_get hl _ hi') ha).cons
          hargs.length_eq (fun j hj => hargs.get hj (by simpa only [hargs.length_eq] using hj)) hlen hi
          (fun j hj => hfs.get hj (by omega))
termination_by (Q.length, sizeOf source + sizeOf current)
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

/-- Lift the replacement's initial-relative lifetime and deep-frozen support
    through the selected physical write, independently of the access context. -/
theorem Access.write_initial_support
    {Γ : LftCtx} {source old new out : Value} {Q : Projs} {Pi : PathElems} {k : Capa}
    (ha : Access Γ source Q k old Pi) (hw : Write source Pi new out)
    (hl : ∀ Γ', old.AllValidLifetimes Γ' → new.AllValidLifetimes Γ')
    (hf : ∀ Γ', BCValueAllFrozenDeep Γ' old → BCValueAllFrozenDeep Γ' new) :
    (∀ Γ', source.AllValidLifetimes Γ' → out.AllValidLifetimes Γ') ∧
    (∀ Γ', BCValueAllFrozenDeep Γ' source → BCValueAllFrozenDeep Γ' out) := by
  induction ha generalizing out with
  | base hQ ht hPi =>
      subst ht
      subst hPi
      rw [hw.nil_inv]
      exact ⟨hl, hf⟩
  | derefBox hv hQ hPi ha ih =>
      subst hv
      subst hPi
      obtain ⟨inner, rfl, hwrite⟩ := hw.cons_inv
      obtain ⟨hl', hf'⟩ := ih hwrite hl hf
      refine ⟨hl', ?_⟩
      intro Γ' h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact hf' Γ' h
  | derefMutBorrow hv hQ hPi hk ha ih =>
      subst hv
      subst hPi
      obtain ⟨inner, rfl, hwrite⟩ := hw.cons_inv
      obtain ⟨hl', hf'⟩ := ih hwrite hl hf
      refine ⟨fun Γ' h => ⟨h.1, h.2.1, hl' Γ' h.2.2⟩, ?_⟩
      intro Γ' h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, h.2.1, hf' Γ' h.2.2⟩
  | derefSharedBorrow hv hQ hPi hk ha ih
  | enterMutableLoan hv hd hQ hPi ha ih | enterSharedLoan hv hk hQ hPi ha ih =>
      subst hv
      subst hPi
      obtain ⟨inner, rfl, hwrite⟩ := hw.cons_inv
      obtain ⟨hl', hf'⟩ := ih hwrite hl hf
      refine ⟨fun Γ' h => ⟨h.1, hl' Γ' h.2⟩, ?_⟩
      intro Γ' h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, hf' Γ' h.2⟩
  | @fieldTuple source old leaf vs i Q P Pi R k hv hget hQ hPi ha ih =>
      subst hv
      subst hPi
      obtain ⟨old', inner, hget', rfl, hwrite⟩ := hw.cons_inv
      have heq := Option.some.inj (hget.symm.trans hget')
      subst old'
      obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hget
      obtain ⟨hl', hf'⟩ := ih hwrite hl hf
      constructor
      · intro Γ' h
        have hchild := live_get h i hi
        rw [heq] at hchild
        exact live_set h (hl' Γ' hchild) i
      · intro Γ' h
        simp only [BCValueAllFrozenDeep] at h ⊢
        have hchild := h _ (List.getElem_mem hi)
        rw [heq] at hchild
        exact frozen_set h (hf' Γ' hchild) i
  | @fieldCons source leaf old T n τs vs i Q P Pi R k hv hget hQ hPi ha ih =>
      subst hv
      subst hPi
      obtain ⟨old', inner, hget', rfl, hwrite⟩ := hw.cons_inv
      have heq := Option.some.inj (hget.symm.trans hget')
      subst old'
      obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hget
      obtain ⟨hl', hf'⟩ := ih hwrite hl hf
      constructor
      · intro Γ' h
        have hchild := live_get h i hi
        rw [heq] at hchild
        exact live_set h (hl' Γ' hchild) i
      · intro Γ' h
        simp only [BCValueAllFrozenDeep] at h ⊢
        have hchild := h _ (List.getElem_mem hi)
        rw [heq] at hchild
        exact frozen_set h (hf' Γ' hchild) i

/-- Lift the replacement leaf's shared bounds to both the ORIGINAL initial and
    the ORIGINAL chosen current output. Lifetime/frozen obligations are also
    transported; this type-level theorem does not construct a runtime link. -/
theorem InitialAccess.finish_write
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source current expanded leaf new new' out out' : Value}
    {Q : Projs} {Pi Pi_current : PathElems}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ) (hl : source.AllValidLifetimes Γ)
    (hb : SharedSubtype D Δ Γ expanded source)
    (ha : Access Γ expanded Q .immut leaf Pi)
    (hlife : ∀ Γ', source.AllValidLifetimes Γ' → expanded.AllValidLifetimes Γ')
    (hfrozen : ∀ Γ', BCValueAllFrozenDeep Γ' source → BCValueAllFrozenDeep Γ' expanded)
    (hr : WriteRelated D Δ Γ expanded Pi current Pi_current)
    (hwrite : Write expanded Pi new out) (hwrite' : Write current Pi_current new' out')
    (hbelow : SharedSubtype D Δ Γ new leaf) (htarget : SharedSubtype D Δ Γ new new')
    (hlnew : ∀ Γ', leaf.AllValidLifetimes Γ' → new.AllValidLifetimes Γ')
    (hfnew : ∀ Γ', BCValueAllFrozenDeep Γ' leaf → BCValueAllFrozenDeep Γ' new) :
    SharedSubtype D Δ Γ out source ∧ SharedSubtype D Δ Γ out out' ∧
    (∀ Γ', source.AllValidLifetimes Γ' → out.AllValidLifetimes Γ') ∧
    (∀ Γ', BCValueAllFrozenDeep Γ' source → BCValueAllFrozenDeep Γ' out) := by
  have hwe := (hb.wellFormed_iff hD).mpr hw
  obtain ⟨hout, houtLive⟩ :=
    ha.write_shared_refinement hbelow (hlnew Γ) hwrite (hlife Γ hl)
  have hwo := (hout.wellFormed_iff hD).mpr hwe
  obtain ⟨hlo, hfo⟩ := ha.write_initial_support hwrite hlnew hfnew
  exact ⟨.trans hD hwo hout hb, hr hwrite hwrite' htarget,
    fun Γ' h => hlo Γ' (hlife Γ' h), fun Γ' h => hfo Γ' (hfrozen Γ' h)⟩

end BorrowCheck.BC

end
