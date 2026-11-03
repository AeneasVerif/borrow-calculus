/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCoverGhost — the ghost links of O-dissolve
  (`reports/p19-restate.md`, Checkpoints 13 and 16). In a sealed context, Subtype-Ghost does
  not apply, so an LLBCα subtyping derivation changes the ghost `τ_c` of a cyclic mutable
  borrow only through Subtype-CyclicMutableBorrow, whose premise is the plain
  `Γ, ∅ ⊢ τ_c ≤ τ'_c`: every cyclic mutable borrow of the target has an origin of the same
  loan in the source whose ghost is a plain subtype of the new one.
-/
module

public import BorrowCheck.LLBCA.Proofs.RetargetLinks
public import BorrowCheck.LLBCA.Proofs.Typing.SharedViewPreservation

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- `v` is not a cyclic mutable borrow. -/
def Value.NotCmb : Value → Prop
  | .cyclicMutBorrow .. => False
  | _ => True

/-- Every cyclic mutable borrow of `target` has an origin of the same loan in `source`,
    whose ghost is a plain subtype of the new ghost in `Γ`. -/
structure Value.CmbGhostOrigins (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (source target : Value) : Prop where
  read : ∀ {Q : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
    Read target Q (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) →
    ∃ (Q₀ : PathElems) (Α₀ : BC.LftSet) (β : Option Lifetime)
      (σ_p_0 σ_p σ_c_0 σ_c : BC.Value) (w_c : Value),
      Read source Q₀ (.cyclicMutBorrow ℓ Α₀ β σ_p_0 σ_p σ_c_0 σ_c w_c) ∧
      BC.Subtype D Δ Γ ∅ σ_c τ_c

namespace Value.CmbGhostOrigins

variable {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

theorem refl {v : Value} : Value.CmbGhostOrigins D Δ Γ v v :=
  ⟨fun {Q} {_} {Α_c} {α} {τ_p_0 τ_p τ_c_0} {τ_c} {v_c} hr =>
    ⟨Q, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hr, .refl rfl⟩⟩

theorem trans {v₀ v₁ v₂ : Value} (h₀₁ : Value.CmbGhostOrigins D Δ Γ v₀ v₁)
    (h₁₂ : Value.CmbGhostOrigins D Δ Γ v₁ v₂) : Value.CmbGhostOrigins D Δ Γ v₀ v₂ := by
  constructor
  intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hr
  obtain ⟨Q₁, A₁, β₁, a₁, b₁, c₁, σ₁, w₁, hr₁, hs₁⟩ := h₁₂.read hr
  obtain ⟨Q₀, A₀, β₀, a₀, b₀, c₀, σ₀, w₀, hr₀, hs₀⟩ := h₀₁.read hr₁
  exact ⟨Q₀, A₀, β₀, a₀, b₀, c₀, σ₀, w₀, hr₀, .transRule hs₀ hs₁⟩

/-- Children of a target that is not a cyclic mutable borrow are linked to values read in
    the source. -/
theorem ofChildren {S T : Value} (hroot : T.NotCmb)
    (hch : ∀ e c', T.childAt e = some c' →
      ∃ (P : PathElems) (c : Value), Read S P c ∧ Value.CmbGhostOrigins D Δ Γ c c') :
    Value.CmbGhostOrigins D Δ Γ S T := by
  constructor
  intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
  cases Q with
  | nil =>
      have heq := Read.det hread (Read.base rfl rfl)
      subst heq
      exact hroot.elim
  | cons e Q =>
      obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp hread
      obtain ⟨P, c, hP, h⟩ := hch e c' hc'
      obtain ⟨Q₀, A₀, β₀, a₀, b₀, c₀, σ₀, w₀, hr₀, hs₀⟩ := h.read hr
      exact ⟨P ++ Q₀, A₀, β₀, a₀, b₀, c₀, σ₀, w₀, hP.append hr₀, hs₀⟩

/-- A value read in the source linked to the whole target. -/
theorem left {S c T : Value} {P : PathElems} (hP : Read S P c)
    (h : Value.CmbGhostOrigins D Δ Γ c T) : Value.CmbGhostOrigins D Δ Γ S T := by
  constructor
  intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
  obtain ⟨Q₀, A₀, β₀, a₀, b₀, c₀, σ₀, w₀, hr₀, hs₀⟩ := h.read hread
  exact ⟨P ++ Q₀, A₀, β₀, a₀, b₀, c₀, σ₀, w₀, hP.append hr₀, hs₀⟩

theorem chain {vl : List Value} {n : Nat} {source target : Value}
    (hfirst : vl[0]? = some source) (hlast : vl[n]? = some target)
    (hsteps : ∀ i, i < n →
      Value.CmbGhostOrigins D Δ Γ (vl[i]?.getD default) (vl[i + 1]?.getD default)) :
    Value.CmbGhostOrigins D Δ Γ source target := by
  have hstart : vl[0]?.getD default = source := by simp [hfirst]
  have hend : vl[n]?.getD default = target := by simp [hlast]
  have hprefix : ∀ i, i ≤ n →
      Value.CmbGhostOrigins D Δ Γ source (vl[i]?.getD default) := by
    intro i hi
    induction i with
    | zero =>
        rw [hstart]
        exact refl
    | succ i ih =>
        exact (ih (Nat.le_trans (Nat.le_succ i) hi)).trans (hsteps i (Nat.lt_of_succ_le hi))
  have hresult := hprefix n (Nat.le_refl n)
  rw [hend] at hresult
  exact hresult

theorem notCmb_of_notCyclicRoot {T : Value} (h : T.NotCyclicRoot) : T.NotCmb := by
  cases T with
  | cyclicMutBorrow => exact h.elim
  | _ => trivial

/-- Transport through a wrapper that both values share (the signature of
    `Value.CyclicLinksR.wrap`). -/
theorem wrap {S T inner inner' : Value} {e : PathElem}
    (_hSinv : ∀ {e' : PathElem} {u : Value},
      S.childAt e' = some u → e' = e ∧ u = inner)
    (hTinv : ∀ {e' : PathElem} {u : Value},
      T.childAt e' = some u → e' = e ∧ u = inner')
    (hSchild : S.childAt e = some inner)
    (_hTchild : T.childAt e = some inner')
    (_hSroot : S.NotCyclicRoot) (hTroot : T.NotCyclicRoot)
    (h : Value.CmbGhostOrigins D Δ Γ inner inner') :
    Value.CmbGhostOrigins D Δ Γ S T := by
  refine ofChildren (notCmb_of_notCyclicRoot hTroot) fun e' c' hc => ?_
  obtain ⟨he, hu⟩ := hTinv hc
  exact ⟨[e'], inner, Read.cons_iff.mpr ⟨inner, he ▸ hSchild, .base rfl rfl⟩, hu ▸ h⟩

/-- Transport through field lists (the signature of `cyclicLinksR_fields`). -/
theorem fields {S T : Value} {vs vs' : List Value}
    (_hS : ∀ {e : PathElem} {u : Value},
      S.childAt e = some u → ∃ i, e = PathElem.field i ∧ vs[i]? = some u)
    (hT : ∀ {e : PathElem} {u : Value},
      T.childAt e = some u → ∃ i, e = PathElem.field i ∧ vs'[i]? = some u)
    (hSfield : ∀ i, i < vs.length → S.childAt (.field i) = vs[i]?)
    (_hTfield : ∀ i, i < vs'.length → T.childAt (.field i) = vs'[i]?)
    (_hSroot : S.NotCyclicRoot) (hTroot : T.NotCyclicRoot)
    (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), Value.CmbGhostOrigins D Δ Γ (vs[i]) (vs'[i])) :
    Value.CmbGhostOrigins D Δ Γ S T := by
  refine ofChildren (notCmb_of_notCyclicRoot hTroot) fun e c' hc => ?_
  obtain ⟨i, rfl, hi⟩ := hT hc
  obtain ⟨hlt', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  have hlt : i < vs.length := hlen ▸ hlt'
  exact ⟨[.field i], vs[i], Read.cons_iff.mpr ⟨vs[i], by
    rw [hSfield i hlt, List.getElem?_eq_getElem hlt], .base rfl rfl⟩, h i hlt⟩

/-- A cyclic mutable borrow kept with the same ghost, its retained value transformed. -/
theorem cyclicMutBorrow {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {inner inner' : Value}
    (h : Value.CmbGhostOrigins D Δ Γ inner inner') :
    Value.CmbGhostOrigins D Δ Γ (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner)
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c inner') := by
  constructor
  intro Q k A γ σ_p_0 σ_p σ_c_0 σ_c w hread
  cases Q with
  | nil =>
      have heq := Read.det hread (Read.base rfl rfl)
      simp only [Value.cyclicMutBorrow.injEq] at heq
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, rfl, -⟩ := heq
      exact ⟨[], _, _, _, _, _, _, _, .base rfl rfl, .refl rfl⟩
  | cons e Q =>
      obtain ⟨child, hchild, hr⟩ := Read.cons_iff.mp hread
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          obtain ⟨Q₀, A₀, β₀, a₀, b₀, c₀, σ₀, w₀, hr₀, hs₀⟩ := h.read hr
          exact ⟨.cycle :: Q₀, A₀, β₀, a₀, b₀, c₀, σ₀, w₀,
            Read.cons_iff.mpr ⟨_, rfl, hr₀⟩, hs₀⟩
      | var | deref | loan | ifThenElse | bot | field i => simp [Value.childAt] at hchild

end Value.CmbGhostOrigins

private theorem listChain_getD' {α : Type} [Inhabited α]
    {R : α → α → Prop} {xs : List α} {n : Nat}
    {source target : α}
    (hlen : xs.length = n + 1)
    (hfirst : xs[0] = source)
    (hlast : xs[n] = target)
    (hsteps : ∀ i (hi : i < n), R xs[i] xs[i + 1]) :
    xs[0]? = some source ∧ xs[n]? = some target ∧
      ∀ i, i < n →
        R (xs[i]?.getD default) (xs[i + 1]?.getD default) := by
  have hzero : 0 < xs.length := by omega
  have hn : n < xs.length := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem hzero, hfirst]
  · rw [List.getElem?_eq_getElem hn, hlast]
  · intro i hi
    have hi₀ : i < xs.length := by omega
    have hi₁ : i + 1 < xs.length := by omega
    rw [List.getElem?_eq_getElem hi₀, List.getElem?_eq_getElem hi₁]
    exact hsteps i hi

/-- **Ghost links of a sealed LLBCα subtyping derivation.** -/
theorem Subtype.cmbGhostOrigins {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') (hsealed : Γ.sealed = true) :
    Value.CmbGhostOrigins D Δ.toBC Γ.toLftCtx v v' := by
  revert hsealed
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Γ _ _ source target _ =>
      Γ.sealed = true → Value.CmbGhostOrigins D Δ.toBC Γ.toLftCtx source target)
    (motive_2 := fun _ _ _ _ _ => True)
  case ghost =>
    intro Γ Α Λ v v' hns _ hs
    rw [hs] at hns
    cases hns
  case literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros
    subst_vars
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  case fnPtr => intros; trivial
  case ifThenElse =>
    intros
    subst_vars
    rename_i ih hs
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | ifThenElse =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact ⟨[.ifThenElse], _, Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩, ih hs⟩
    | var | deref | loan | cycle | bot | field i => simp [Value.childAt] at hc
  case ifThenElse => intros; trivial
  case resLoan =>
    intros
    subst_vars
    rename_i ih _ hs
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact ⟨[.loan], _, Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩, ih hs⟩
    | var | deref | ifThenElse | cycle | bot | field i => simp [Value.childAt] at hc
  case activatedResLoan | activatedResBorrow =>
    intros
    subst_vars
    rename_i ih hs
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact ⟨[.loan], _, Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩, ih hs⟩
    | var | deref | ifThenElse | cycle | bot | field i => simp [Value.childAt] at hc
  case cyclicResLoan =>
    intros
    subst_vars
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact ⟨[.loan], _, Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩, .refl⟩
    | var | deref | ifThenElse | cycle | bot | field i => simp [Value.childAt] at hc
  case resBorrow | cyclicResBorrow =>
    intros
    subst_vars
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  case activatedResLoanLeft | activatedResBorrowLeft =>
    intros
    subst_vars
    rename_i ih hs
    exact .left (P := [.loan]) (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩) (ih hs)
  case activatedResLoanRight | activatedResBorrowRight =>
    intros
    subst_vars
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact ⟨[], _, .base rfl rfl, .refl⟩
    | var | deref | ifThenElse | cycle | bot | field i => simp [Value.childAt] at hc
  case resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow =>
    intros; trivial
  case refl =>
    intro Γ Α Λ source target heq _
    subst target
    exact .refl
  case transRule =>
    intro Γ Α Λ v₀ v₁ v₂ _ _ ih₀₁ ih₁₂ hs
    exact (ih₀₁ hs).trans (ih₁₂ hs)
  case mutBorrow =>
    intro Γ Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih hs
    subst source target
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | deref =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact ⟨[.deref], _, Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩, ih hs⟩
    | var | loan | ifThenElse | cycle | bot | field i => simp [Value.childAt] at hc
  case deadMutBorrow =>
    intros
    subst_vars
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  case shrBorrow =>
    intros
    subst_vars
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  case deadShrBorrow =>
    intros
    subst_vars
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  case mutLoan =>
    intros
    subst_vars
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  case virtualMutLoan =>
    intro Γ Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hle hprefix hinner
      hseq hbase hforget ih _ hs
    subst source target
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact ⟨[.loan], _, Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩, ih hs⟩
    | var | deref | ifThenElse | cycle | bot | field i => simp [Value.childAt] at hc
  case fakeMutLoan =>
    intro Γ Α Λ source target inner inner' α β
      hsource htarget hle hinner ih hs
    subst source target
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact ⟨[.loan], _, Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩, ih hs⟩
    | var | deref | ifThenElse | cycle | bot | field i => simp [Value.childAt] at hc
  case virtualMutLoanDeadLeft =>
    intro Γ Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih hs
    subst source
    obtain ⟨hfirst', hlast', ih'⟩ :=
      listChain_getD' hlen hfirst hlast (fun i hi => ih i hi rfl)
    exact .left (P := [.loan]) (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
      (Value.CmbGhostOrigins.chain hfirst' hlast' ih')
  case fakeMutLoanDeadLeft =>
    intro Γ Α Λ source target inner α hsource hdead hinner ih hs
    subst source
    exact .left (P := [.loan]) (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩) (ih hs)
  case shrLoan =>
    intro Γ Α Λ source target inner inner' vis vis' ℓ α β
      hsource htarget hle hguard hinner ih hs
    subst source target
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact ⟨[.loan], _, Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩, ih rfl⟩
    | var | deref | ifThenElse | cycle | bot | field i => simp [Value.childAt] at hc
  case shrLoanDeadLeft =>
    intro Γ Α Λ source target inner vis ℓ α
      hsource hdead hinner ih hs
    subst source
    exact .left (P := [.loan]) (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩) (ih rfl)
  case box =>
    intro Γ Α Λ source target inner inner'
      hsource htarget hinner ih hs
    subst source target
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | deref =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact ⟨[.deref], _, Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩, ih hs⟩
    | var | loan | ifThenElse | cycle | bot | field i => simp [Value.childAt] at hc
  case tuple =>
    intro Γ Α Λ source target vs vs' hsource htarget hlen
      hcomponents ih hs
    subst source target
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | field i =>
        simp only [Value.childAt] at hc
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hc
        subst hget
        have hiSource : i < vs.length := by omega
        exact ⟨[.field i], vs[i], Read.cons_iff.mpr ⟨_,
          by simp [Value.childAt, List.getElem?_eq_getElem hiSource], .base rfl rfl⟩,
          ih i hiSource hs⟩
    | var | deref | loan | ifThenElse | cycle | bot => simp [Value.childAt] at hc
  case adt =>
    intro Γ Α Λ source target T n cns cns' βs βs' τs_b τs_c vs vs' ηs ηs' τ_h_0? τ'_h_0?
      hsource htarget hshape hshape' hhid hlenη hlenτ hcompτ hargs hpinCons hpin hlen
      hcomponents hfields ih hs
    subst source target
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | field i =>
        simp only [Value.childAt] at hc
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hc
        subst hget
        have hiSource : i < vs.length := by omega
        exact ⟨[.field i], vs[i], Read.cons_iff.mpr ⟨_,
          by simp [Value.childAt, List.getElem?_eq_getElem hiSource], .base rfl rfl⟩,
          ih i hiSource hs⟩
    | var | deref | loan | ifThenElse | cycle | bot => simp [Value.childAt] at hc
  case bot =>
    intro Γ Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih _ hs
    subst source target
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | bot =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact ⟨[], _, .base rfl rfl, ih hs⟩
    | var | deref | loan | ifThenElse | cycle | field i => simp [Value.childAt] at hc
  case botBotEmpty =>
    intros
    subst_vars
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  case botBotValue =>
    intro Γ Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih _ hs
    subst source target
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | bot =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact ⟨[.bot], _, Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩, ih hs⟩
    | var | deref | loan | ifThenElse | cycle | field i => simp [Value.childAt] at hc
  case virtualMutLoanRight =>
    intro Γ Α Λ source target inner inner' α τ_f τs
      hsource htarget hlive hinner hforget hbase hseq ih _ hs
    subst source target
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact ⟨[], _, .base rfl rfl, ih hs⟩
    | var | deref | ifThenElse | cycle | bot | field i => simp [Value.childAt] at hc
  case fakeMutLoanRight =>
    intro Γ Α Λ source target inner inner' α
      hsource htarget hinner ih hs
    subst source target
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact ⟨[], _, .base rfl rfl, ih hs⟩
    | var | deref | ifThenElse | cycle | bot | field i => simp [Value.childAt] at hc
  case shrLoanRight =>
    intro Γ Α Λ source target inner inner' vis ℓ α
      hsource htarget hfresh hfreshSource hguard hinner ih hs
    subst source target
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact ⟨[], _, .base rfl rfl, ih rfl⟩
    | var | deref | ifThenElse | cycle | bot | field i => simp [Value.childAt] at hc
  case cyclicMutBorrow =>
    intro Γ Α Λ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc _
    subst source target
    constructor
    intro Q k A γ σ_p_0 σ_p σ_c_0 σ_c w hread
    cases Q with
    | nil =>
        have heq := Read.det hread (Read.base rfl rfl)
        simp only [Value.cyclicMutBorrow.injEq] at heq
        obtain ⟨rfl, rfl, -, rfl, rfl, rfl, rfl, rfl⟩ := heq
        exact ⟨[], _, _, _, _, _, _, _, .base rfl rfl, hc⟩
    | cons e Q =>
        obtain ⟨child, hchild, hr⟩ := Read.cons_iff.mp hread
        cases e with
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hchild
            subst child
            exact ⟨.cycle :: Q, _, _, _, _, _, _, _,
              Read.cons_iff.mpr ⟨_, rfl, hr⟩, .refl rfl⟩
        | var | deref | loan | ifThenElse | bot | field i => simp [Value.childAt] at hchild
  case cyclicMutLoan =>
    intros
    subst_vars
    refine .ofChildren trivial fun e c' hc => ?_
    cases e with
    | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case adt => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial

theorem SubtypeSteps.cmbGhostOrigins {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value}
    (hsteps : SubtypeSteps D Δ Γ v v') (hsealed : Γ.sealed = true) :
    Value.CmbGhostOrigins D Δ.toBC Γ.toLftCtx v v' := by
  induction hsteps with
  | refl => exact .refl
  | step hsub => exact hsub.cmbGhostOrigins hsealed
  | trans _ _ ih₀ ih₁ => exact ih₀.trans ih₁

/-- Ghost links of a subtyped-value sequence in a sealed context (O-dissolve). -/
theorem subtypedValSequence.cmbGhostOrigins {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {source target : Value} {τs : List BC.Value}
    (hseq : subtypedValSequence D Δ Γ Α Λ source τs target) (hsealed : Γ.sealed = true) :
    Value.CmbGhostOrigins D Δ.toBC Γ.toLftCtx source target := by
  obtain ⟨vl, hlen, hfirst, hlast, hsubs, -, -⟩ := hseq.exists_chain_tail
  obtain ⟨hf, hl, hst⟩ :=
    listChain_getD' hlen hfirst hlast (fun i hi => (hsubs i hi).cmbGhostOrigins hsealed)
  exact .chain hf hl hst

end BorrowCheck.LLBCA

end
