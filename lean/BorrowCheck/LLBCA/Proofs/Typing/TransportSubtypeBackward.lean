import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
import BorrowCheck.LLBCA.Proofs.Typing.SubtypeTrans
import BorrowCheck.LLBCA.Typing
import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.BC.Proofs.Reorganization

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem subtypeSequence.append_one {Δ : TyVarCtx} {Γ : LftCtx} {τ_f τ' : BC.Value}
    {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ τ_f τs)
    (hsub : BC.Subtype D Δ.toBC Γ (latestFuture τ_f τs) τ') :
    subtypeSequence D Δ Γ τ_f (τs ++ [τ']) := by
  induction τs generalizing τ_f with
  | nil =>
      simpa [subtypeSequence, latestFuture] using hsub
  | cons τ τs ih =>
      exact ⟨hseq.1, ih hseq.2 hsub⟩

@[simp] theorem latestFuture_append_one (τ_f τ' : BC.Value)
    (τs : List BC.Value) :
    latestFuture τ_f (τs ++ [τ']) = τ' := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih => exact ih τ

private theorem exists_freshLoanOutside (Λ : Finset LoanId) :
    ∃ ℓ, ℓ ∉ Λ := by
  let n := (Λ.toList.map LLBC.LoanId.id).foldr Nat.max 0 + 1
  refine ⟨⟨n⟩, ?_⟩
  intro hmem
  have hid : n ∈ Λ.toList.map LLBC.LoanId.id :=
    List.mem_map.mpr ⟨⟨n⟩, by simpa using hmem, rfl⟩
  have hle : ∀ (xs : List Nat) (k : Nat),
      k ∈ xs → k ≤ xs.foldr Nat.max 0 := by
    intro xs
    induction xs with
    | nil =>
        intro k hk
        simp at hk
    | cons x xs ih =>
        intro k hk
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih k hk) (Nat.le_max_right _ _)
  exact (Nat.not_succ_le_self _) (hle _ n hid)

noncomputable def bcValueWork (τ : BC.Value) : Nat :=
  4 * (sizeOf τ + 1)

noncomputable def bcListWork : List BC.Value → Nat
  | [] => 0
  | τ :: τs => bcValueWork τ + bcListWork τs

@[simp] theorem bcListWork_append_one
    (τs : List BC.Value) (τ : BC.Value) :
    bcListWork (τs ++ [τ]) = bcListWork τs + bcValueWork τ := by
  induction τs with
  | nil => simp [bcListWork]
  | cons τ' τs ih =>
      simp only [List.cons_append, bcListWork, ih, Nat.add_assoc]

mutual
noncomputable def Value.transportWork : Value → Nat
  | .lit lv => 1 + sizeOf lv
  | .var name v => 1 + sizeOf name + v.transportWork
  | .tuple vs => 2 + Values.transportWork vs + vs.length
  | .mutLoan _ α₀ α τ_f τs =>
      1 + sizeOf α₀ + sizeOf α +
        bcValueWork τ_f + bcListWork τs + τs.length
  | .mutBorrow _ α₀ α τ_p v =>
      1 + sizeOf α₀ + sizeOf α + sizeOf τ_p + v.transportWork
  | .deadMutBorrow α τ_p τ_c none =>
      1 + sizeOf α + sizeOf τ_p + sizeOf τ_c
  | .deadMutBorrow α τ_p τ_c (some v) =>
      1 + sizeOf α + sizeOf τ_p + sizeOf τ_c + v.transportWork
  | .virtualMutLoan α₀ α v τ_f τs =>
      1 + sizeOf α₀ + sizeOf α + v.transportWork +
        bcValueWork τ_f + bcListWork τs + τs.length
  | .fakeMutLoan α v => 1 + sizeOf α + v.transportWork
  | .shrLoan _ α v => 1 + sizeOf α + v.transportWork
  | .shrBorrow _ P α₀ τ₀ α τ =>
      1 + sizeOf P + sizeOf α₀ + sizeOf τ₀ + sizeOf α + sizeOf τ
  | .deadShrBorrow α τ none => 1 + sizeOf α + sizeOf τ
  | .deadShrBorrow α τ (some v) =>
      1 + sizeOf α + sizeOf τ + v.transportWork
  | .box v => 1 + v.transportWork
  | .adt T n? _ αs τs βs τs' vs =>
      3 + sizeOf T + sizeOf n? + sizeOf αs + bcListWork τs + sizeOf βs +
        bcListWork τs' + Values.transportWork vs + vs.length
  | .bot none τ => 1 + sizeOf τ
  | .bot (some v) τ => 1 + v.transportWork + sizeOf τ

noncomputable def Values.transportWork : List Value → Nat
  | [] => 0
  | v :: vs => v.transportWork + Values.transportWork vs
end

mutual
def Value.NoHardPending
    (Alpha : Finset Lifetime) : Value → Prop
  | .lit _ => True
  | .var _ v => v.NoHardPending Alpha
  | .tuple vs => Values.NoHardPending Alpha vs
  | .mutLoan _ α₀ α _ _ =>
      α₀ ∉ Alpha ∧ α ∉ Alpha
  | .mutBorrow _ α₀ _ _ v =>
      α₀ ∉ Alpha ∧ v.NoHardPending Alpha
  | .deadMutBorrow _ _ _ none => True
  | .deadMutBorrow _ _ _ (some v) => v.NoHardPending Alpha
  | .virtualMutLoan α₀ α v _ _ =>
      α₀ ∉ Alpha ∧ α ∉ Alpha ∧ v.NoHardPending Alpha
  | .fakeMutLoan _ v => v.NoHardPending Alpha
  | .shrLoan _ _ v => v.NoHardPending Alpha
  | .shrBorrow _ _ α₀ _ _ _ => α₀ ∉ Alpha
  | .deadShrBorrow _ _ none => True
  | .deadShrBorrow _ _ (some v) => v.NoHardPending Alpha
  | .box v => v.NoHardPending Alpha
  -- The lifetime parameters of an ADT designate no loan nor borrow, so only the
  -- fields can carry a pending obligation.
  | .adt _ _ _ _ _ _ _ vs => Values.NoHardPending Alpha vs
  | .bot none _ => True
  | .bot (some v) _ => v.NoHardPending Alpha

def Values.NoHardPending
    (Alpha : Finset Lifetime) : List Value → Prop
  | [] => True
  | v :: vs =>
      v.NoHardPending Alpha ∧ Values.NoHardPending Alpha vs
end

@[simp] theorem Values.transportWork_append_one
    (vs : List Value) (v : Value) :
    Values.transportWork (vs ++ [v]) =
      Values.transportWork vs + v.transportWork := by
  induction vs with
  | nil => simp [Values.transportWork]
  | cons head tail ih =>
      simp only [List.cons_append, Values.transportWork, ih, Nat.add_assoc]

theorem Values.transportWork_get_le (vs : List Value) (i : Nat)
    (hi : i < vs.length) :
    vs[i].transportWork ≤ Values.transportWork vs := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero, Values.transportWork]
          omega
      | succ i =>
          simp only [List.getElem_cons_succ, Values.transportWork]
          have hi' : i < vs.length := by simpa using hi
          exact Nat.le_trans (ih i hi') (Nat.le_add_left _ _)

theorem bcListWork_le_tuple (τs : List BC.Value) :
    bcListWork τs ≤ bcValueWork (.tuple τs) := by
  induction τs with
  | nil =>
      simp [bcListWork, bcValueWork]
  | cons τ τs ih =>
      simp only [bcListWork, bcValueWork,
        BC.Value.tuple.sizeOf_spec, List.cons.sizeOf_spec] at ih ⊢
      omega

/-- A sharper bound than `bcListWork_le_tuple`, without the tuple wrapper's
    constant: it is needed for the ADT cases, whose `transportWork` already
    charges the type-argument lists. -/
theorem bcListWork_le_sizeOf (τs : List BC.Value) :
    bcListWork τs ≤ 4 * sizeOf τs := by
  induction τs with
  | nil => simp [bcListWork]
  | cons τ τs ih =>
      simp only [bcListWork, bcValueWork, List.cons.sizeOf_spec] at ih ⊢
      omega

theorem Values.NoHardPending.get {Alpha : Finset Lifetime}
    {vs : List Value} (h : Values.NoHardPending Alpha vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].NoHardPending Alpha := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Values.WellFormed.append_one {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value} {v : Value}
    (hvs : Values.WellFormed D Δ Γ vs) (hv : v.WellFormed D Δ Γ) :
    Values.WellFormed D Δ Γ (vs ++ [v]) := by
  induction vs with
  | nil => exact ⟨hv, trivial⟩
  | cons head tail ih => exact ⟨hvs.1, ih hvs.2⟩

theorem Values.MutLoansLive.append_one {Γ : LftCtx}
    {vs : List Value} {v : Value}
    (hvs : Values.MutLoansLive Γ vs) (hv : v.MutLoansLive Γ) :
    Values.MutLoansLive Γ (vs ++ [v]) := by
  induction vs with
  | nil => exact ⟨hv, trivial⟩
  | cons head tail ih => exact ⟨hvs.1, ih hvs.2⟩

theorem Values.AllValidLifetimes.append_one {Γ : LftCtx}
    {vs : List Value} {v : Value}
    (hvs : Values.AllValidLifetimes Γ vs)
    (hv : v.AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ (vs ++ [v]) := by
  induction vs with
  | nil => exact ⟨hv, trivial⟩
  | cons head tail ih => exact ⟨hvs.1, ih hvs.2⟩

theorem Values.NoHardPending.append_one {Alpha : Finset Lifetime}
    {vs : List Value} {v : Value}
    (hvs : Values.NoHardPending Alpha vs)
    (hv : v.NoHardPending Alpha) :
    Values.NoHardPending Alpha (vs ++ [v]) := by
  induction vs with
  | nil => exact ⟨hv, trivial⟩
  | cons head tail ih => exact ⟨hvs.1, ih hvs.2⟩

theorem BC.Values.AllLive.get {Γ : LftCtx} {τs : List BC.Value}
    (h : BC.Values.AllLive Γ τs) (i : Nat) (hi : i < τs.length) :
    BC.Value.AllLive Γ τs[i] := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private theorem tupleLoanSet_mono {vs ws : List Value}
    (hmem : ∀ v, v ∈ vs → v ∈ ws) :
    (Value.tuple vs).loanSet ⊆ (Value.tuple ws).loanSet := by
  intro ℓ hℓ
  simp only [Value.loanSet_tuple, List.mem_toFinset] at hℓ ⊢
  induction vs with
  | nil => simp [Values.loans] at hℓ
  | cons v vs ih =>
      simp only [Values.loans, List.mem_append] at hℓ
      cases hℓ with
      | inl hv =>
          exact Values.loans_of_mem (hmem v (by simp)) hv
      | inr hvs =>
          exact ih (fun w hw => hmem w (by simp [hw])) hvs

private theorem loanSet_get_subset_tuple (vs : List Value)
    (i : Nat) (hi : i < vs.length) :
    vs[i].loanSet ⊆ (Value.tuple vs).loanSet := by
  intro ℓ hℓ
  simp only [Value.loanSet, List.mem_toFinset] at hℓ ⊢
  exact Values.loans_of_getElem?_eq_some
    (List.getElem?_eq_getElem hi) hℓ

/-- LLBCα subtyping is antitone in the set of loan identifiers reserved by
    the surrounding value. -/
theorem Subtype.antiLoanSet {Δ : TyVarCtx} {Γ : LftCtx} {Λ Λ' : Finset LoanId}
    {v v' : Value}
    (hΛ : Λ ⊆ Λ')
    (hsub : Subtype D Δ Γ Λ' v v') :
    Subtype D Δ Γ Λ v v' :=
  hsub.narrowLoans hΛ

set_option maxHeartbeats 1000000 in
/-- Transport BC subtyping back to LLBCα. Concrete mutable loans must have
    live current lifetimes because they contain no value that
    `Subtype-MutableLoan-Dead-Left` could expose (we may eliminate
    virtual mutable loans or fake mutable loans through subtyping, but real
    mutable loans can only be eliminated by reorganizing the context).

    This is a key lemma to prove the case `Subtype-VirtualMutableLoan-Right`
    of the theorem that states that there is a forward simulation when
    applying `Reorg-Subtype` (the proof of `transportSubtypeBackward` itself
    actually also has to do something similar in the case `Subtype-VirtualMutableLoan-Right`),
    and when proving the cases `ReorgEnd-VirtualMutLoan` and `ReorgEnd-MutableBorrow-Kill` of
    the forward simulation about `ReorgEnd`.

    For the `ReorgEnd` theorems in particular, the key difficulty is to prove that
    the shared views over the mutable loan are preserved: the idea is to prove that
    there exists a sequence of subtypes (by means of this theorem) that satisfies the
    stored future views, then use the fact that shared views are preserved by subtyping
    (see the shared view preservation theorem). As we need the precondition `v.MutLoansLive Γ`,
    the proof of simulation about reorganization must end the inner mutable loans before
    ending the outer mutable borrows.
-/
private theorem transportSubtypeBackwardCore {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {v : Value} {τ τ' : BC.Value}
    (hD : D.WellFormed)
    (hΓ : LftCtxWellFormed Γ)
    (hΛ : v.loanSet ⊆ Λ)
    (hml : v.MutLoansLive Γ)
    (hwf : v.WellFormed D Δ Γ)
    (hto : ToBC v τ)
    (hsub : BC.Subtype D Δ.toBC Γ τ τ') :
    (∃ v', Subtype D Δ Γ Λ v v' ∧ ToBC v' τ' ∧
      v'.WellFormed D Δ Γ ∧ v'.MutLoansLive Γ ∧
      v'.transportWork ≤ v.transportWork + bcValueWork τ' ∧
      (∀ {Γ' : LftCtx}, v.AllValidLifetimes Γ' →
        BC.Value.AllLive Γ' τ' →
        v'.AllValidLifetimes Γ') ∧
      (∀ (Alpha : Finset Lifetime),
        v.NoHardPending Alpha →
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.NoHardPending Alpha)) ∧
    (∀ {Λ₀ : Finset LoanId} {τs : List BC.Value},
      Λ₀ ⊆ Λ →
      subtypeSequence D Δ Γ τ τs →
      ∃ v', subtypedValSequence D Δ Γ Λ₀ v τs v' ∧
        ToBC v' (latestFuture τ τs) ∧
        v'.WellFormed D Δ Γ ∧ v'.MutLoansLive Γ ∧
        v'.transportWork ≤ v.transportWork + bcListWork τs ∧
        (∀ {Γ' : LftCtx}, v.AllValidLifetimes Γ' →
          (∀ τ' ∈ τs, BC.Value.AllLive Γ' τ') →
          v'.AllValidLifetimes Γ') ∧
        (∀ (Alpha : Finset Lifetime),
          v.NoHardPending Alpha →
          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
          v'.NoHardPending Alpha)) := by
  have key : ∀ n,
      (∀ {Γ : LftCtx} {Λ : Finset LoanId} {v : Value}
        {τ τ' : BC.Value},
        LftCtxWellFormed Γ →
        v.loanSet ⊆ Λ →
        ToBC v τ → v.WellFormed D Δ Γ →
        v.MutLoansLive Γ →
        BC.Subtype D Δ.toBC Γ τ τ' →
        v.transportWork + bcValueWork τ' < n →
        ∃ v', Subtype D Δ Γ Λ v v' ∧ ToBC v' τ' ∧
          v'.WellFormed D Δ Γ ∧ v'.MutLoansLive Γ ∧
          v'.transportWork ≤ v.transportWork + bcValueWork τ' ∧
          (∀ {Γ' : LftCtx}, v.AllValidLifetimes Γ' →
            BC.Value.AllLive Γ' τ' →
            v'.AllValidLifetimes Γ') ∧
          (∀ (Alpha : Finset Lifetime),
            v.NoHardPending Alpha →
            (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
            v'.NoHardPending Alpha)) ∧
      (∀ {Γ : LftCtx} {Λ₀ Λ : Finset LoanId}
        {v : Value} {τ : BC.Value} {τs : List BC.Value},
        LftCtxWellFormed Γ →
        Λ₀ ⊆ Λ →
        v.loanSet ⊆ Λ →
        ToBC v τ → v.WellFormed D Δ Γ →
        v.MutLoansLive Γ →
        subtypeSequence D Δ Γ τ τs →
        v.transportWork + bcListWork τs + τs.length < n →
        ∃ v', subtypedValSequence D Δ Γ Λ₀ v τs v' ∧
          ToBC v' (latestFuture τ τs) ∧
          v'.WellFormed D Δ Γ ∧ v'.MutLoansLive Γ ∧
          v'.transportWork ≤ v.transportWork + bcListWork τs ∧
          (∀ {Γ' : LftCtx}, v.AllValidLifetimes Γ' →
            (∀ τ' ∈ τs, BC.Value.AllLive Γ' τ') →
            v'.AllValidLifetimes Γ') ∧
          (∀ (Alpha : Finset Lifetime),
            v.NoHardPending Alpha →
            (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
            v'.NoHardPending Alpha)) := by
    intro n
    induction n with
    | zero =>
        constructor
        · intro Γ Λ v τ τ' hΓ hΛ hto hwf hml hsub hsize
          omega
        · intro Γ Λ₀ Λ v τ τs hΓ hΛ₀ hΛ hto hwf hml hseq hsize
          omega
    | succ n ih =>
        constructor
        · intro Γ Λ v τ τ' hΓ hΛ hto hwf hml hsub hsize
          /- The BC types at both ends of the subtyping derivation are well
             formed: `τ` because it is the conversion of the well-formed source
             value, `τ'` because subtyping preserves well-formedness. -/
          have hwfτ : BC.Value.WellFormed D Δ.toBC τ := hto.toBC_eq ▸ hwf.toBC
          have hwfτ' : BC.Value.WellFormed D Δ.toBC τ' :=
            (BC.Subtype.wellFormed_compat hD hsub).1.mp hwfτ
          cases hsub with
          | refl heq =>
              subst heq
              exact ⟨v, .refl rfl, hto, hwf, hml,
                ⟨by omega, fun hal _ => hal,
                  fun _ hnone _ =>
                    hnone⟩⟩
          | bot hsource htarget hforget hcompat =>
              subst hsource
              subst htarget
              have hforgetV : Forgettable D Δ Γ false v :=
                transportForgettableBackward hD hwf hto hforget
              exact ⟨.bot (some v) _, .bot rfl rfl (.refl rfl)
                hforgetV ⟨τ, hto, BC.Compat.symm hcompat⟩,
                .bot rfl rfl, ⟨hforgetV,
                  ⟨τ, hto, BC.Compat.symm hcompat⟩, hwf,
                  BC.Value.WellFormed.bot_iff.mp hwfτ'⟩, hml,
                ⟨by
                  simp only [Value.transportWork, bcValueWork,
                    BC.Value.bot.sizeOf_spec]
                  omega,
                fun hal _ => hal,
                fun _ hnone _ =>
                  hnone⟩⟩
          | mutBorrowDeadRight htarget hdead hforget hpc hcompat =>
              subst htarget
              have hforgetV : Forgettable D Δ Γ false v :=
                transportForgettableBackward hD hwf hto hforget
              exact ⟨.deadMutBorrow _ _ _ (some v),
                .mutBorrowDeadRight rfl hdead hforgetV hpc
                  ⟨τ, hto, hcompat⟩,
                .deadMutBorrow rfl rfl,
                ⟨hpc, hdead, ⟨τ, hto, hcompat⟩,
                  hforgetV, hwf,
                  (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ').2.1,
                  (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ').2.2⟩, hml,
                ⟨by
                  simp only [Value.transportWork, bcValueWork,
                    BC.Value.mutBorrow.sizeOf_spec]
                  omega,
                fun hal htarget =>
                  ⟨htarget.1, htarget.2.1,
                    htarget.2.2, hal⟩,
                fun _ hnone _ =>
                  hnone⟩⟩
          | shrBorrowDeadRight htarget hdead hforget hcompat =>
              subst htarget
              have hforgetV : Forgettable D Δ Γ false v :=
                transportForgettableBackward hD hwf hto hforget
              exact ⟨.deadShrBorrow _ _ (some v),
                .shrBorrowDeadRight rfl hdead hforgetV
                  ⟨τ, hto, hcompat⟩,
                .deadShrBorrow rfl rfl,
                ⟨hdead, ⟨τ, hto, hcompat⟩, hforgetV, hwf,
                  BC.Value.WellFormed.shrBorrow_iff.mp hwfτ'⟩, hml,
                ⟨by
                  simp only [Value.transportWork, bcValueWork,
                    BC.Value.shrBorrow.sizeOf_spec]
                  omega,
                fun hal htarget =>
                  ⟨htarget.1, htarget.2, hal⟩,
                fun _ hnone _ =>
                  hnone⟩⟩
          | mutLoanRight hsource htarget hinner hforget =>
              subst hsource
              subst htarget
              rename_i α τ_inner
              cases α with
              | none =>
                  obtain ⟨v', hsubV, hto', hwf', hml', hwork',
                      hvalid', hclean'⟩ :=
                    ih.1 hΓ hΛ hto hwf hml hinner (by
                      simp only [bcValueWork,
                        BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                      omega)
                  exact ⟨.fakeMutLoan none v',
                    .fakeMutLoanRight rfl rfl hsubV,
                    .fakeMutLoan rfl hto' rfl, hwf', hml',
                    ⟨by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.mutLoan.sizeOf_spec] at hwork' ⊢
                      omega,
                    fun hal htarget =>
                      ⟨trivial, hvalid' hal htarget.2⟩,
                    fun Alpha hnone hdead =>
                      hclean' Alpha hnone hdead⟩⟩
              | some α =>
                  by_cases hlive : BC.LftLive Γ α
                  · have hforgetV : Forgettable D Δ Γ true v :=
                      transportForgettableBackward hD hwf hto hforget
                    exact ⟨.virtualMutLoan α α v _ [],
                      .virtualMutLoanRight rfl rfl hlive
                        (.refl rfl)
                        hforgetV hto hinner trivial,
                      .virtualMutLoan rfl rfl,
                      ⟨hwf, BC.LftLe.refl rfl,
                        ⟨τ, hto, hinner⟩, trivial, hforgetV,
                        BC.Value.WellFormed.mutLoan_iff.mp hwfτ',
                        by simp⟩, hml,
                      ⟨by
                        simp only [Value.transportWork, bcValueWork,
                          bcListWork, List.length_nil,
                          BC.Value.mutLoan.sizeOf_spec,
                          Option.some.sizeOf_spec]
                        omega,
                      fun hal htarget =>
                        ⟨htarget.1, htarget.1, hal,
                          htarget.2, by simp⟩,
                      fun Alpha hnone hdead =>
                        have hαnot : α ∉ Alpha := fun hα =>
                          hΓ.not_live_of_dead (hdead α hα) hlive
                        ⟨hαnot, hαnot, hnone⟩⟩⟩
                  · have hdead : BC.LftDead Γ (some α) := .mem hlive
                    have hinner' :=
                      hinner.mono (BC.Ctx.Le.kill_dead_reverse hdead)
                    obtain ⟨v', hsubV, hto', hwf', hml', hwork',
                        hvalid', hclean'⟩ :=
                      ih.1 hΓ hΛ hto hwf hml hinner' (by
                        simp only [bcValueWork,
                          BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                        omega)
                    exact ⟨.fakeMutLoan (some α) v',
                      .fakeMutLoanRight rfl rfl hsubV,
                      .fakeMutLoan rfl hto' rfl, hwf', hml',
                      ⟨by
                        simp only [Value.transportWork, bcValueWork,
                          BC.Value.mutLoan.sizeOf_spec] at hwork' ⊢
                        omega,
                      fun hal htarget =>
                        ⟨htarget.1, hvalid' hal htarget.2⟩,
                      fun Alpha hnone hdead =>
                        hclean' Alpha hnone hdead⟩⟩
          | mutLoanSame hsource htarget hinner =>
              subst hsource
              subst htarget
              obtain ⟨v', hsubV, hto', hwf', hml', hwork',
                  hvalid', hclean'⟩ :=
                ih.1 hΓ hΛ hto hwf hml hinner (by
                  simp only [bcValueWork,
                    BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                  omega)
              exact ⟨.fakeMutLoan _ v',
                .fakeMutLoanRight rfl rfl hsubV,
                .fakeMutLoan rfl hto' rfl, hwf', hml',
                ⟨by
                  simp only [Value.transportWork, bcValueWork,
                    BC.Value.mutLoan.sizeOf_spec] at hwork' ⊢
                  omega,
                fun hal htarget =>
                  ⟨htarget.1, hvalid' hal htarget.2⟩,
                fun Alpha hnone hdead =>
                  hclean' Alpha hnone hdead⟩⟩
          | shrLoanRight hsource htarget hinner =>
              subst hsource
              subst htarget
              obtain ⟨ℓ, hfresh⟩ := exists_freshLoanOutside Λ
              obtain ⟨v', hsubV, hto', hwf', hml', hwork',
                  hvalid', hclean'⟩ :=
                ih.1 hΓ (Finset.Subset.trans hΛ
                    (Finset.subset_insert ℓ Λ)) hto hwf hml hinner (by
                    simp only [bcValueWork,
                      BC.Value.shrLoan.sizeOf_spec] at hsize ⊢
                    omega)
              exact ⟨.shrLoan ℓ _ v',
                .shrLoanRight rfl rfl hfresh
                  (fun hmem => hfresh (hΛ hmem)) hsubV,
                .shrLoan rfl hto' rfl, hwf', hml',
                ⟨by
                  simp only [Value.transportWork, bcValueWork,
                    BC.Value.shrLoan.sizeOf_spec] at hwork' ⊢
                  omega,
                fun hal htarget =>
                  ⟨htarget.1, hvalid' hal htarget.2⟩,
                fun Alpha hnone hdead =>
                  hclean' Alpha hnone hdead⟩⟩
          | mutBorrow hsource htarget hα hpromise hcurrent =>
              subst hsource
              subst htarget
              rename_i α β τ_p τ'_p τ_c τ'_c
              have hwfP : BC.Value.WellFormed D Δ.toBC τ_p :=
                (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ).2.1
              have hwfC : BC.Value.WellFormed D Δ.toBC τ_c :=
                (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ).2.2
              have hwfP' : BC.Value.WellFormed D Δ.toBC τ'_p :=
                (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ').2.1
              have hwfC' : BC.Value.WellFormed D Δ.toBC τ'_c :=
                (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ').2.2
              cases hto with
              | mutBorrow hv htoInner htype =>
                  injection htype
                  subst_vars
                  rename_i ℓ α₀ α τ_p v_c τ_c
                  have hΛInner : v_c.loanSet ⊆ Λ := by
                    intro k hk
                    exact hΛ (by
                      rw [Value.loanSet_mutBorrow]
                      exact Finset.mem_insert_of_mem hk)
                  obtain ⟨v', hsubV, hto', hwf', hml', hwork',
                      hvalid', hclean'⟩ :=
                    ih.1 (Λ := insert ℓ Λ) hΓ
                      (Finset.Subset.trans hΛInner
                        (Finset.subset_insert ℓ Λ))
                      htoInner hwf.2.2.1 hml hcurrent (by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.mutBorrow.sizeOf_spec] at hsize ⊢
                      omega)
                  obtain ⟨τ_compat, htoCompat, hcompat⟩ := hwf.2.1
                  have hcompatEq : τ_compat = τ_c :=
                    htoCompat.toBC_eq.symm.trans htoInner.toBC_eq
                  subst τ_compat
                  have hcompat' : BC.Compat D τ'_c τ'_p :=
                    BC.Compat.trans (BC.Compat.symm (hcurrent.toCompat hD hwfC))
                      (BC.Compat.trans hcompat
                        (BC.Compat.symm (hpromise.toCompat hD hwfP')))
                  exact ⟨.mutBorrow ℓ α₀ β τ'_p v',
                    .mutBorrow rfl rfl hα hpromise hsubV,
                    .mutBorrow rfl hto' rfl,
                    ⟨BC.LftLe.trans hα hwf.1,
                      ⟨τ'_c, hto', hcompat'⟩, hwf', hwfP'⟩, hml',
                    ⟨by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.mutBorrow.sizeOf_spec] at hwork' ⊢
                      omega,
                    fun hal htarget =>
                      ⟨hal.1, htarget.1, htarget.2.1,
                        hvalid' hal.2.2.2 htarget.2.2⟩,
                    fun Alpha hnone hdead =>
                      by
                        change α₀ ∉ Alpha ∧
                          v_c.NoHardPending Alpha at hnone
                        exact ⟨hnone.1,
                          hclean' Alpha hnone.2 hdead⟩⟩⟩
              | deadMutBorrow hv htype =>
                  injection htype
                  subst_vars
                  rename_i α τ_p τ_c v_inner
                  cases v_inner with
                  | none =>
                      exact ⟨.deadMutBorrow β τ'_p τ'_c none,
                        .deadMutBorrow rfl rfl hα hpromise hcurrent,
                        .deadMutBorrow rfl rfl,
                        ⟨BC.Compat.trans (hpromise.toCompat hD hwfP')
                            (BC.Compat.trans hwf.1 (hcurrent.toCompat hD hwfC)),
                          BC.LftDead.leDead hwf.2.1 hα,
                          hwfP', hwfC'⟩, trivial,
                        ⟨by
                          simp only [Value.transportWork, bcValueWork,
                            BC.Value.mutBorrow.sizeOf_spec]
                          omega,
                        fun hal htarget =>
                          ⟨htarget.1, htarget.2.1,
                            htarget.2.2⟩,
                        fun _ _ _ => trivial⟩⟩
                  | some v_inner =>
                      have hbc : BC.Subtype D Δ.toBC Γ
                          (.mutBorrow α τ_p τ_c)
                          (.mutBorrow β τ'_p τ'_c) :=
                        .mutBorrow rfl rfl hα hpromise hcurrent
                      obtain ⟨τ_compat, htoCompat, hcompat⟩ :=
                        hwf.2.2.1
                      have hcompatTarget : CompatType D v_inner
                          (.mutBorrow β τ'_p τ'_c) := by
                        refine ⟨τ_compat, htoCompat, ?_⟩
                        exact BC.Compat.trans hcompat (hbc.toCompat hD hwfτ)
                      exact ⟨.deadMutBorrow β τ'_p τ'_c (some v_inner),
                        .deadMutBorrow rfl rfl hα hpromise hcurrent,
                        .deadMutBorrow rfl rfl,
                        ⟨BC.Compat.trans (hpromise.toCompat hD hwfP')
                            (BC.Compat.trans hwf.1 (hcurrent.toCompat hD hwfC)),
                          BC.LftDead.leDead hwf.2.1 hα,
                          hcompatTarget,
                          hwf.2.2.2.1, hwf.2.2.2.2.1,
                          hwfP', hwfC'⟩, hml,
                        ⟨by
                          simp only [Value.transportWork, bcValueWork,
                            BC.Value.mutBorrow.sizeOf_spec]
                          omega,
                        fun hal htarget =>
                          ⟨htarget.1, htarget.2.1,
                            htarget.2.2, hal.2.2.2⟩,
                        fun _ hnone _ => hnone⟩⟩
              | var hv htype => simp at htype
              | lit hv htype => simp [BC.Literal.Val.toType] at htype
              | tuple hv htype _ _ => simp at htype
              | mutLoan hv htype => simp at htype
              | virtualMutLoan hv htype => simp at htype
              | fakeMutLoan hv _ htype => simp at htype
              | shrLoan hv _ htype => simp at htype
              | shrBorrow hv htype => simp at htype
              | deadShrBorrow hv htype => simp at htype
              | box hv _ htype => simp at htype
              | bot hv htype => simp at htype
              | adt hv htype => simp at htype
              | cons hv _ _ htype => simp at htype
          | shrBorrow hsource htarget hα hshared =>
              subst hsource
              subst htarget
              rename_i α β τ_inner τ'_inner
              have hwfI : BC.Value.WellFormed D Δ.toBC τ_inner :=
                BC.Value.WellFormed.shrBorrow_iff.mp hwfτ
              have hwfI' : BC.Value.WellFormed D Δ.toBC τ'_inner :=
                BC.Value.WellFormed.shrBorrow_iff.mp hwfτ'
              cases hto with
              | shrBorrow hv htype =>
                  injection htype
                  subst_vars
                  rename_i ℓ P α₀ τ₀ α τ_inner
                  exact ⟨.shrBorrow ℓ P α₀ τ₀ β τ'_inner,
                    .shrBorrow rfl rfl hα hshared,
                    .shrBorrow rfl rfl,
                    ⟨BC.LftLe.trans hα hwf.1,
                      BC.SharedSubtype.trans hD hwf.2.2.1 hwf.2.1 hshared,
                      hwf.2.2.1, hwfI'⟩, trivial,
                    ⟨by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.shrBorrow.sizeOf_spec]
                      omega,
                    fun hal htarget =>
                      ⟨hal.1, hal.2.1,
                        htarget.1, htarget.2⟩,
                    fun _ hnone _ => hnone⟩⟩
              | deadShrBorrow hv htype =>
                  injection htype
                  subst_vars
                  rename_i α τ_inner v_inner
                  cases v_inner with
                  | none =>
                      exact ⟨.deadShrBorrow β τ'_inner none,
                        .deadShrBorrow rfl rfl hα hshared,
                        .deadShrBorrow rfl rfl,
                        ⟨BC.LftDead.leDead hwf.1 hα, hwfI'⟩, trivial,
                        ⟨by
                          simp only [Value.transportWork, bcValueWork,
                            BC.Value.shrBorrow.sizeOf_spec]
                          omega,
                        fun hal htarget =>
                          ⟨htarget.1, htarget.2⟩,
                        fun _ _ _ => trivial⟩⟩
                  | some v_inner =>
                      obtain ⟨τ_compat, htoCompat, hcompat⟩ :=
                        hwf.2.1
                      have hcompatTarget : CompatType D v_inner
                          (.shrBorrow β τ'_inner) := by
                        refine ⟨τ_compat, htoCompat, ?_⟩
                        exact BC.Compat.trans hcompat
                          (BC.Compat.shrBorrow rfl rfl
                            (hshared.toCompat hD hwfI))
                      exact ⟨.deadShrBorrow β τ'_inner (some v_inner),
                        .deadShrBorrow rfl rfl hα hshared,
                        .deadShrBorrow rfl rfl,
                        ⟨BC.LftDead.leDead hwf.1 hα,
                          hcompatTarget,
                          hwf.2.2.1, hwf.2.2.2.1, hwfI'⟩, hml,
                        ⟨by
                          simp only [Value.transportWork, bcValueWork,
                            BC.Value.shrBorrow.sizeOf_spec]
                          omega,
                        fun hal htarget =>
                          ⟨htarget.1, htarget.2,
                            hal.2.2⟩,
                        fun _ hnone _ => hnone⟩⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | mutLoan hsource htarget hα hinner =>
              subst hsource
              subst htarget
              rename_i α β τ_inner τ'_inner
              cases hto with
              | mutLoan hv htype =>
                  injection htype
                  subst_vars
                  rename_i ℓ α₀ current τ_f τs
                  cases β with
                  | none =>
                      exact False.elim
                        (hΓ.not_le_none hml hα)
                  | some β =>
                      have hseq :=
                        subtypeSequence.append_one hwf.2.1 hinner
                      exact ⟨.mutLoan ℓ α₀ β τ_f (τs ++ [τ'_inner]),
                        .mutLoan rfl rfl hα ⟨[τ'_inner], rfl⟩ hseq,
                        .mutLoan rfl (by
                          simp only [latestFuture_append_one]),
                        ⟨BC.LftLe.trans hwf.1 hα, hseq, hwf.2.2.1, by
                          intro t ht
                          rcases List.mem_append.mp ht with ht | ht
                          · exact hwf.2.2.2 t ht
                          · simp only [List.mem_singleton] at ht
                            subst t
                            exact BC.Value.WellFormed.mutLoan_iff.mp hwfτ'⟩,
                        hΓ.2 current β hml hα,
                        ⟨by
                          simp only [Value.transportWork, bcValueWork,
                            bcListWork_append_one, List.length_append,
                            List.length_singleton,
                            BC.Value.mutLoan.sizeOf_spec,
                            Option.some.sizeOf_spec]
                          omega,
                        fun hal htarget =>
                          ⟨hal.1, htarget.1, hal.2.2.1, by
                            intro t ht
                            rcases List.mem_append.mp ht with ht | ht
                            · exact hal.2.2.2 t ht
                            · simp only [List.mem_singleton] at ht
                              subst t
                              exact htarget.2⟩,
                        fun Alpha hnone hdead =>
                          ⟨hnone.1, fun hβ => hΓ.not_live_of_dead
                            (hdead β hβ)
                            (hΓ.2 current β hml hα)⟩⟩⟩
              | virtualMutLoan hv htype =>
                  injection htype
                  subst_vars
                  rename_i α₀ current v_inner τ_f τs
                  cases β with
                  | none =>
                      change v_inner.loanSet ⊆ Λ at hΛ
                      obtain ⟨τ_v, htoInner, hbase⟩ := hwf.2.2.1
                      have hcurrentDead :
                          BC.LftDead Γ (some current) :=
                        .mem (fun hlive =>
                          hΓ.not_le_none hlive hα)
                      have hfixedDead :
                          BC.LftDead Γ (some α₀) :=
                        .leDead hcurrentDead hwf.2.1
                      have hbaseΓ : BC.Subtype D Δ.toBC Γ τ_v τ_f :=
                        hbase.mono
                          (BC.Ctx.Le.kill_dead_reverse hfixedDead)
                      have hfullSeq :
                          subtypeSequence D Δ Γ τ_v (τ_f :: τs) :=
                        ⟨hbaseΓ, hwf.2.2.2.1⟩
                      obtain ⟨v_f, hseqV, hto_f, hwf_f, hml_f,
                          hwork_f, hvalid_f, hclean_f⟩ :=
                        ih.2 hΓ Finset.Subset.rfl hΛ htoInner hwf.1
                          hml hfullSeq (by
                            simp only [Value.transportWork, bcListWork,
                              List.length_cons, bcValueWork] at hsize ⊢
                            omega)
                      have hsubExpose :
                          Subtype D Δ Γ Λ
                            (.virtualMutLoan α₀ current v_inner τ_f τs)
                            v_f :=
                        Subtype.virtualMutLoanDeadLeftRule
                          rfl hcurrentDead hseqV
                      have hΛFinal :
                          v_f.loanSet ⊆ Λ ∪ v_f.loanSet :=
                        Finset.subset_union_right
                      obtain ⟨v', hsubFinal, hto', hwf', hml',
                          hwork', hvalid', hclean'⟩ :=
                        ih.1 hΓ hΛFinal hto_f hwf_f hml_f hinner (by
                          simp only [Value.transportWork, bcValueWork,
                            bcListWork,
                            BC.Value.mutLoan.sizeOf_spec] at hsize hwork_f ⊢
                          omega)
                      have hwrap :
                          Subtype D Δ Γ (Λ ∪ v_f.loanSet) v_f
                            (.fakeMutLoan none v') :=
                        .fakeMutLoanRight rfl rfl hsubFinal
                      have hsubResult :
                          Subtype D Δ Γ Λ
                            (.virtualMutLoan α₀ current v_inner τ_f τs)
                            (.fakeMutLoan none v') :=
                        Subtype.trans hsubExpose hwrap
                          (Finset.union_subset Finset.subset_union_left
                            (Finset.Subset.trans hΛ
                              Finset.subset_union_left))
                      exact ⟨.fakeMutLoan none v', hsubResult,
                        .fakeMutLoan rfl hto' rfl, hwf', hml',
                        ⟨by
                          simp only [Value.transportWork, bcValueWork,
                            bcListWork,
                            BC.Value.mutLoan.sizeOf_spec] at hwork_f hwork' ⊢
                          omega,
                        fun hal htarget => by
                          have hvf := hvalid_f hal.2.2.1 (by
                            intro t ht
                            rcases List.mem_cons.mp ht with rfl | ht
                            · exact hal.2.2.2.1
                            · exact hal.2.2.2.2 t ht)
                          exact ⟨trivial, hvalid' hvf htarget.2⟩,
                        fun Alpha hnone hdead =>
                          hclean' Alpha
                            (hclean_f Alpha hnone.2.2 hdead) hdead⟩⟩
                  | some β =>
                      by_cases hβlive : BC.LftLive Γ β
                      · obtain ⟨τ_v, htoInner, hbase⟩ := hwf.2.2.1
                        have hseq :=
                          subtypeSequence.append_one hwf.2.2.2.1 hinner
                        exact ⟨.virtualMutLoan α₀ β v_inner
                            τ_f (τs ++ [τ'_inner]),
                          .virtualMutLoan rfl rfl hα
                            ⟨[τ'_inner], rfl⟩
                            (.refl rfl) hseq htoInner hbase
                            hwf.2.2.2.2.1,
                          .virtualMutLoan rfl (by
                            simp only [latestFuture_append_one]),
                          ⟨hwf.1, BC.LftLe.trans hwf.2.1 hα,
                            hwf.2.2.1, hseq, hwf.2.2.2.2.1,
                            hwf.2.2.2.2.2.1, by
                              intro t ht
                              rcases List.mem_append.mp ht with ht | ht
                              · exact hwf.2.2.2.2.2.2 t ht
                              · simp only [List.mem_singleton] at ht
                                subst t
                                exact BC.Value.WellFormed.mutLoan_iff.mp
                                  hwfτ'⟩, hml,
                          ⟨by
                            simp only [Value.transportWork, bcValueWork,
                              bcListWork_append_one, List.length_append,
                              List.length_singleton,
                              BC.Value.mutLoan.sizeOf_spec,
                              Option.some.sizeOf_spec]
                            omega,
                          fun hal htarget =>
                            ⟨hal.1, htarget.1, hal.2.2.1,
                              hal.2.2.2.1, by
                                intro t ht
                                rcases List.mem_append.mp ht with ht | ht
                                · exact hal.2.2.2.2 t ht
                                · simp only [List.mem_singleton] at ht
                                  subst t
                                  exact htarget.2⟩,
                          fun Alpha hnone hdead =>
                            ⟨hnone.1,
                              fun hβ => hΓ.not_live_of_dead
                                (hdead β hβ) hβlive,
                              hnone.2.2⟩⟩⟩
                      · have hβdead : BC.LftDead Γ (some β) :=
                          .mem hβlive
                        have hcurrentDead :
                            BC.LftDead Γ (some current) :=
                          .leDead hβdead hα
                        have hfixedDead :
                            BC.LftDead Γ (some α₀) :=
                          .leDead hcurrentDead hwf.2.1
                        change v_inner.loanSet ⊆ Λ at hΛ
                        change v_inner.MutLoansLive Γ at hml
                        obtain ⟨τ_v, htoInner, hbase⟩ := hwf.2.2.1
                        have hbaseΓ : BC.Subtype D Δ.toBC Γ τ_v τ_f :=
                          hbase.mono
                            (BC.Ctx.Le.kill_dead_reverse hfixedDead)
                        have hfullSeq :
                            subtypeSequence D Δ Γ τ_v (τ_f :: τs) :=
                          ⟨hbaseΓ, hwf.2.2.2.1⟩
                        obtain ⟨v_f, hseqV, hto_f, hwf_f, hml_f,
                            hwork_f, hvalid_f, hclean_f⟩ :=
                          ih.2 hΓ Finset.Subset.rfl hΛ htoInner hwf.1
                            hml hfullSeq (by
                              simp only [Value.transportWork, bcListWork,
                                List.length_cons, bcValueWork] at hsize ⊢
                              omega)
                        have hsubExpose :
                            Subtype D Δ Γ Λ
                              (.virtualMutLoan α₀ current
                                v_inner τ_f τs) v_f :=
                          Subtype.virtualMutLoanDeadLeftRule
                            rfl hcurrentDead hseqV
                        have hΛFinal :
                            v_f.loanSet ⊆ Λ ∪ v_f.loanSet :=
                          Finset.subset_union_right
                        obtain ⟨v', hsubFinal, hto', hwf', hml',
                            hwork', hvalid', hclean'⟩ :=
                          ih.1 hΓ hΛFinal hto_f hwf_f hml_f
                            hinner (by
                              simp only [Value.transportWork, bcValueWork,
                                bcListWork,
                                BC.Value.mutLoan.sizeOf_spec] at hsize hwork_f ⊢
                              omega)
                        have hwrap :
                            Subtype D Δ Γ (Λ ∪ v_f.loanSet) v_f
                              (.fakeMutLoan (some β) v') :=
                          .fakeMutLoanRight rfl rfl hsubFinal
                        have hsubResult :
                            Subtype D Δ Γ Λ
                              (.virtualMutLoan α₀ current
                                v_inner τ_f τs)
                              (.fakeMutLoan (some β) v') :=
                          Subtype.trans hsubExpose hwrap
                            (Finset.union_subset
                              Finset.subset_union_left
                              (Finset.Subset.trans hΛ
                                Finset.subset_union_left))
                        exact ⟨.fakeMutLoan (some β) v', hsubResult,
                          .fakeMutLoan rfl hto' rfl, hwf', hml',
                          ⟨by
                            simp only [Value.transportWork, bcValueWork,
                              bcListWork,
                              BC.Value.mutLoan.sizeOf_spec] at hwork_f hwork' ⊢
                            omega,
                          fun hal htarget => by
                            have hvf := hvalid_f hal.2.2.1 (by
                              intro t ht
                              rcases List.mem_cons.mp ht with rfl | ht
                              · exact hal.2.2.2.1
                              · exact hal.2.2.2.2 t ht)
                            exact ⟨htarget.1,
                              hvalid' hvf htarget.2⟩,
                          fun Alpha hnone hdead =>
                            hclean' Alpha
                              (hclean_f Alpha hnone.2.2 hdead) hdead⟩⟩
              | fakeMutLoan hv htoInner htype =>
                  injection htype
                  subst_vars
                  rename_i source v_inner τ_inner
                  change v_inner.loanSet ⊆ Λ at hΛ
                  change v_inner.WellFormed D Δ Γ at hwf
                  change v_inner.MutLoansLive Γ at hml
                  obtain ⟨v', hsubV, hto', hwf', hml', hwork',
                      hvalid', hclean'⟩ :=
                    ih.1 hΓ hΛ htoInner hwf hml hinner (by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.mutLoan.sizeOf_spec] at hsize ⊢
                      omega)
                  exact ⟨.fakeMutLoan β v',
                    .fakeMutLoan rfl rfl hα hsubV,
                    .fakeMutLoan rfl hto' rfl, hwf', hml',
                    ⟨by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.mutLoan.sizeOf_spec] at hwork' ⊢
                      omega,
                    fun hal htarget =>
                      ⟨htarget.1, hvalid' hal.2 htarget.2⟩,
                    fun Alpha hnone hdead =>
                      hclean' Alpha hnone hdead⟩⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | shrLoan hsource htarget hα hinner =>
              subst hsource
              subst htarget
              rename_i α β τ_inner τ'_inner
              cases hto with
              | shrLoan hv htoInner htype =>
                  injection htype
                  subst_vars
                  rename_i ℓ α v_inner τ_inner
                  change v_inner.WellFormed D Δ Γ at hwf
                  change v_inner.MutLoansLive Γ at hml
                  have hΛInner : v_inner.loanSet ⊆ Λ := by
                    intro k hk
                    exact hΛ (by
                      rw [Value.loanSet_shrLoan]
                      exact Finset.mem_insert_of_mem hk)
                  obtain ⟨v', hsubV, hto', hwf', hml', hwork',
                      hvalid', hclean'⟩ :=
                    ih.1 (Λ := insert ℓ Λ) hΓ
                      (Finset.Subset.trans hΛInner
                        (Finset.subset_insert ℓ Λ))
                      htoInner hwf hml hinner (by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.shrLoan.sizeOf_spec] at hsize ⊢
                      omega)
                  exact ⟨.shrLoan ℓ β v',
                    .shrLoan rfl rfl hα hsubV,
                    .shrLoan rfl hto' rfl, hwf', hml',
                    ⟨by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.shrLoan.sizeOf_spec] at hwork' ⊢
                      omega,
                    fun hal htarget =>
                      ⟨htarget.1, hvalid' hal.2 htarget.2⟩,
                    fun Alpha hnone hdead =>
                      hclean' Alpha hnone hdead⟩⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | box hsource htarget hinner =>
              subst hsource
              subst htarget
              cases hto with
              | box hv htoInner htype =>
                  injection htype
                  subst_vars
                  rename_i v_inner τ_inner
                  change v_inner.loanSet ⊆ Λ at hΛ
                  change v_inner.WellFormed D Δ Γ at hwf
                  change v_inner.MutLoansLive Γ at hml
                  obtain ⟨v', hsubV, hto', hwf', hml', hwork',
                      hvalid', hclean'⟩ :=
                    ih.1 hΓ hΛ htoInner hwf hml hinner (by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.box.sizeOf_spec] at hsize ⊢
                      omega)
                  exact ⟨.box v', .box rfl rfl hsubV,
                    .box rfl hto' rfl, hwf', hml',
                    ⟨by
                      simp only [Value.transportWork, bcValueWork,
                        BC.Value.box.sizeOf_spec] at hwork' ⊢
                      omega,
                    fun hal htarget =>
                      hvalid' hal htarget,
                    fun Alpha hnone hdead =>
                      hclean' Alpha hnone hdead⟩⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | tuple hsource htarget hlen hcomponents =>
              subst hsource
              subst htarget
              cases hto with
              | tuple hv htype hlenTo htos =>
                  injection htype
                  subst_vars
                  rename_i τs' vs τs
                  classical
                  change Values.WellFormed D Δ Γ vs at hwf
                  change Values.MutLoansLive Γ vs at hml
                  have build : ∀ i, (hi : i ≤ vs.length) →
                      ∃ outs : List Value,
                        outs.length = i ∧
                        (∀ j (hj : j < i)
                            (hjOut : j < outs.length),
                          Subtype D Δ Γ
                            (Λ ∪ (Value.tuple (outs.take j)).loanSet)
                            (vs.get ⟨j, by omega⟩)
                            (outs.get ⟨j, hjOut⟩)) ∧
                        (∀ j (hj : j < i)
                            (hjOut : j < outs.length),
                          ToBC (outs.get ⟨j, hjOut⟩)
                            (τs'.get ⟨j, by omega⟩)) ∧
                        Values.WellFormed D Δ Γ outs ∧
                        Values.MutLoansLive Γ outs ∧
                        Values.transportWork outs ≤
                          Values.transportWork (vs.take i) +
                            bcListWork (τs'.take i) ∧
                        (∀ {Γ' : LftCtx},
                          Values.AllValidLifetimes Γ' vs →
                          BC.Values.AllLive Γ' τs' →
                          Values.AllValidLifetimes Γ' outs) ∧
                        (∀ (Alpha : Finset Lifetime),
                          Values.NoHardPending Alpha vs →
                          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                          Values.NoHardPending Alpha outs) := by
                    intro i hi
                    induction i with
                    | zero =>
                        exact ⟨[], rfl, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), trivial, trivial,
                          by simp [Values.transportWork, bcListWork],
                          (fun _ _ => trivial),
                          (fun _ _ _ => trivial)⟩
                    | succ i ihi =>
                        have hiElem : i < vs.length := by omega
                        have hiTarget : i < τs'.length := by omega
                        obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                            hwfOut, hmlOut, hworkOut, hvalidOut,
                            hcleanOut⟩ := ihi (by omega)
                        have hΛi :
                            vs[i].loanSet ⊆
                              Λ ∪ (Value.tuple outs).loanSet := by
                          intro ℓ hℓ
                          exact Finset.mem_union_left _
                            (hΛ (loanSet_get_subset_tuple vs i hiElem hℓ))
                        obtain ⟨out, hsubOut, htoOut, hwfOne, hmlOne,
                            hworkOne, hvalidOne, hcleanOne⟩ :=
                          ih.1 hΓ hΛi (htos i hiElem)
                            (Values.WellFormed.get hwf i hiElem)
                            (Values.MutLoansLive.get hml i hiElem)
                            (hcomponents i (by omega)) (by
                              have hvWork :=
                                Values.transportWork_get_le vs i hiElem
                              have hτSize :=
                                BC.Value.getElem_size_lt τs' i hiTarget
                              simp only [Value.transportWork,
                                bcValueWork] at hsize ⊢
                              omega)
                        refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
                          Values.WellFormed.append_one hwfOut hwfOne,
                          Values.MutLoansLive.append_one hmlOut hmlOne,
                          ?_, ?_, ?_⟩
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert hsubsOut j hji (by omega) using 1
                            · rw [List.take_append_of_le_length (by omega)]
                            · simp only [List.get_eq_getElem]
                              exact List.getElem_append_left (by omega)
                          · have hjiEq : j = i := by omega
                            subst j
                            have htakeOut : outs.take i = outs :=
                              (List.take_eq_self_iff outs).mpr (by omega)
                            simpa [hlenOut,
                              htakeOut,
                              List.take_append_of_le_length
                                (show i ≤ outs.length by omega)] using
                              hsubOut
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert htosOut j hji (by omega) using 1
                            simp only [List.get_eq_getElem]
                            exact List.getElem_append_left (by omega)
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using htoOut
                        · have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          have htakeTargets :
                              τs'.take (i + 1) =
                                τs'.take i ++ [τs'[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiTarget]
                            rfl
                          rw [Values.transportWork_append_one,
                            htakeVs, htakeTargets,
                            Values.transportWork_append_one,
                            bcListWork_append_one]
                          omega
                        · intro Γ' hal htarget
                          exact Values.AllValidLifetimes.append_one
                            (hvalidOut hal htarget)
                            (hvalidOne
                              (Values.AllValidLifetimes.get
                                hal i hiElem)
                              (BC.Values.AllLive.get
                                htarget i hiTarget))
                        · intro Alpha hnone hdead
                          exact Values.NoHardPending.append_one
                            (hcleanOut Alpha hnone hdead)
                            (hcleanOne Alpha
                              (Values.NoHardPending.get
                                hnone i hiElem)
                              hdead)
                  obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                      hwfOut, hmlOut, hworkOut, hvalidOut,
                      hcleanOut⟩ := build vs.length (by omega)
                  have htakeVs : vs.take vs.length = vs :=
                    (List.take_eq_self_iff vs).mpr (by omega)
                  have htakeTargets : τs'.take vs.length = τs' :=
                    (List.take_eq_self_iff τs').mpr (by omega)
                  rw [htakeVs, htakeTargets] at hworkOut
                  have hbcWork := bcListWork_le_tuple τs'
                  exact ⟨.tuple outs,
                    .tuple rfl rfl hlenOut.symm (fun i hi => by
                      apply Subtype.antiLoanSet
                        (hsub := hsubsOut i hi (by omega))
                      intro ℓ hℓ
                      simp only [Finset.mem_union] at hℓ ⊢
                      rcases hℓ with (hbase | hprefix)
                      · rcases hbase with hbase | hother
                        · exact Or.inl hbase
                        · exact Or.inl (hΛ (tupleLoanSet_mono
                            (fun w hw => by
                              simp only [List.mem_append] at hw
                              rcases hw with hw | hw
                              · exact List.mem_of_mem_take hw
                              · exact List.mem_of_mem_drop hw)
                            hother))
                      · exact Or.inr hprefix),
                    .tuple rfl rfl (by omega)
                      (fun i hi => htosOut i (by omega) hi),
                    hwfOut, hmlOut,
                    ⟨by
                      simp only [Value.transportWork]
                      omega,
                    fun hal htarget =>
                      hvalidOut hal htarget,
                    fun Alpha hnone hdead =>
                      hcleanOut Alpha hnone hdead⟩⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | mutLoanDeadLeft hsource htarget hdead hinner =>
              subst hsource
              subst htarget
              rename_i α τ_inner
              cases hto with
              | mutLoan hv htype =>
                  injection htype
                  subst_vars
                  exact False.elim
                    (hΓ.not_live_of_dead hdead hml)
              | virtualMutLoan hv htype =>
                  injection htype
                  subst_vars
                  rename_i α₀ current v_inner τ_f τs
                  change v_inner.loanSet ⊆ Λ at hΛ
                  obtain ⟨τ_v, htoInner, hbase⟩ := hwf.2.2.1
                  have hfixedDead :
                      BC.LftDead Γ (some α₀) :=
                    .leDead hdead hwf.2.1
                  have hbaseΓ : BC.Subtype D Δ.toBC Γ τ_v τ_f :=
                    hbase.mono
                      (BC.Ctx.Le.kill_dead_reverse hfixedDead)
                  have hfullSeq :
                      subtypeSequence D Δ Γ τ_v (τ_f :: τs) :=
                    ⟨hbaseΓ, hwf.2.2.2.1⟩
                  obtain ⟨v_f, hseqV, hto_f, hwf_f, hml_f,
                      hwork_f, hvalid_f, hclean_f⟩ :=
                    ih.2 hΓ Finset.Subset.rfl hΛ htoInner hwf.1
                      hml hfullSeq (by
                        simp only [Value.transportWork, bcListWork,
                          List.length_cons, bcValueWork] at hsize ⊢
                        omega)
                  have hsubExpose :
                      Subtype D Δ Γ Λ
                        (.virtualMutLoan α₀ current v_inner τ_f τs)
                        v_f :=
                    Subtype.virtualMutLoanDeadLeftRule
                      rfl hdead hseqV
                  have hΛFinal :
                      v_f.loanSet ⊆ Λ ∪ v_f.loanSet :=
                    Finset.subset_union_right
                  obtain ⟨v', hsubFinal, hto', hwf', hml',
                      hwork', hvalid', hclean'⟩ :=
                    ih.1 hΓ hΛFinal hto_f hwf_f hml_f hinner (by
                      simp only [Value.transportWork, bcValueWork,
                        bcListWork] at hsize hwork_f ⊢
                      omega)
                  have hsubResult :
                      Subtype D Δ Γ Λ
                        (.virtualMutLoan α₀ current v_inner τ_f τs)
                        v' :=
                    Subtype.trans hsubExpose hsubFinal
                      (Finset.union_subset Finset.subset_union_left
                        (Finset.Subset.trans hΛ
                          Finset.subset_union_left))
                  exact ⟨v', hsubResult, hto', hwf', hml',
                    ⟨by
                      simp only [Value.transportWork, bcValueWork,
                        bcListWork] at hwork_f hwork' ⊢
                      omega,
                    fun hal htarget => by
                      have hvf := hvalid_f hal.2.2.1 (by
                        intro t ht
                        rcases List.mem_cons.mp ht with rfl | ht
                        · exact hal.2.2.2.1
                        · exact hal.2.2.2.2 t ht)
                      exact hvalid' hvf htarget,
                    fun Alpha hnone hdead =>
                      hclean' Alpha
                        (hclean_f Alpha hnone.2.2 hdead) hdead⟩⟩
              | fakeMutLoan hv htoInner htype =>
                  injection htype
                  subst_vars
                  rename_i source v_inner τ_inner
                  change v_inner.loanSet ⊆ Λ at hΛ
                  change v_inner.WellFormed D Δ Γ at hwf
                  change v_inner.MutLoansLive Γ at hml
                  obtain ⟨v', hsubV, hto', hwf', hml', hwork',
                      hvalid', hclean'⟩ :=
                    ih.1 hΓ hΛ htoInner hwf hml hinner (by
                      simp only [Value.transportWork, bcValueWork] at hsize ⊢
                      omega)
                  exact ⟨v', .fakeMutLoanDeadLeft rfl hdead hsubV,
                    hto', hwf', hml',
                    ⟨by
                      simp only [Value.transportWork, bcValueWork] at hwork' ⊢
                      omega,
                    fun hal htarget =>
                      hvalid' hal.2 htarget,
                    fun Alpha hnone hdead =>
                      hclean' Alpha hnone hdead⟩⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | shrLoanDeadLeft hsource htarget hdead hinner =>
              subst hsource
              subst htarget
              rename_i α τ_inner
              cases hto with
              | shrLoan hv htoInner htype =>
                  injection htype
                  subst_vars
                  rename_i ℓ α v_inner τ_inner
                  change v_inner.WellFormed D Δ Γ at hwf
                  change v_inner.MutLoansLive Γ at hml
                  have hΛInner : v_inner.loanSet ⊆ Λ := by
                    intro k hk
                    exact hΛ (by
                      rw [Value.loanSet_shrLoan]
                      exact Finset.mem_insert_of_mem hk)
                  obtain ⟨v', hsubV, hto', hwf', hml', hwork',
                      hvalid', hclean'⟩ :=
                    ih.1 (Λ := insert ℓ Λ) hΓ
                      (Finset.Subset.trans hΛInner
                        (Finset.subset_insert ℓ Λ))
                      htoInner hwf hml hinner (by
                      simp only [Value.transportWork, bcValueWork] at hsize ⊢
                      omega)
                  exact ⟨v', .shrLoanDeadLeft rfl hdead hsubV,
                    hto', hwf', hml',
                    ⟨by
                      simp only [Value.transportWork, bcValueWork] at hwork' ⊢
                      omega,
                    fun hal htarget =>
                      hvalid' hal.2 htarget,
                    fun Alpha hnone hdead =>
                      hclean' Alpha hnone hdead⟩⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | adt hsource htarget hlenα hlft hlenτ hargs =>
              rename_i T βs βs' τs' τs''
              subst hsource
              subst htarget
              clear ih hsize
              cases hto with
              | @adt _ _ _ n? αs τs _ _ vs hv hτ =>
                  injection hτ with hT hβ hτs
                  subst hT; subst hβ; subst hτs
                  subst hv
                  have hbcsub :
                      BC.Subtype D Δ.toBC Γ (.adt T βs τs')
                        (.adt T βs' τs'') :=
                    .adt rfl rfl hlenα hlft hlenτ hargs
                  obtain ⟨⟨hmem, hlenβ, hlenτs, hview,
                      nn, hnn, hnnlt, hmatch⟩, hwfvs⟩ := hwf
                  have hokf : BC.SubstWfOk D (D.lookup T) Δ.toBC τs' τs'' :=
                    ⟨hD, hlenτs.symm, hlenτs.symm.trans hlenτ,
                      (BC.Value.WellFormed.adt_iff.mp hwfτ).2,
                      (BC.Value.WellFormed.adt_iff.mp hwfτ').2,
                      List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
                        simp only [List.length_map] at h₀ h₁
                        simp only [List.getElem_map]
                        exact (hargs i h₀).toShape)⟩
                  have hfsub : ∀ (m : Nat) k
                      (hk : k < ((D.lookup T).fieldTypes m βs τs').length),
                      BC.Subtype D Δ.toBC Γ
                        ((D.lookup T).fieldTypes m βs τs')[k]
                        (((D.lookup T).fieldTypes m βs' τs'')[k]'(by
                          simpa only [BC.TypeDecl.fieldTypes,
                            List.length_map] using hk)) :=
                    fun m => BC.TypeDecl.fieldTypes_subtype (hD.consistent T)
                      (hD.wfVarianceCond T) (hD.wellFormedCtors T) hokf
                      hlenα hlft hlenτ hargs
                  have hlenf : ∀ m : Nat,
                      ((D.lookup T).fieldTypes m βs τs').length =
                        ((D.lookup T).fieldTypes m βs' τs'').length := by
                    intro m; simp [BC.TypeDecl.fieldTypes]
                  have hhasType : ∀ (n : Nat), n? = some n →
                      n < (D.lookup T).constructors.length →
                      ∀ k (hk : k < vs.length)
                        (hk' : k < ((D.lookup T).fieldTypes n βs' τs'').length),
                        HasType D Δ Γ vs[k]
                          ((D.lookup T).fieldTypes n βs' τs'')[k] := by
                    intro n hn _ k hk hk'
                    obtain rfl : n = nn := by
                      rw [hnn] at hn; exact (Option.some.inj hn).symm
                    obtain ⟨hlenvf, _, hhas⟩ := hmatch _ rfl
                    obtain ⟨μ, hμ, hsubμ⟩ := hhas rfl k hk (by
                      rw [hlenf n]; exact hk')
                    exact ⟨μ, hμ, BC.Subtype.trans hD
                      (hμ.toBC_eq ▸ (Values.WellFormed.get hwfvs.1 k hk).toBC)
                      hsubμ (hfsub n k (by rw [hlenf n]; exact hk'))⟩
                  have hcompatType : ∀ (n : Nat), n? = some n →
                      ∀ k (hk : k < vs.length)
                        (hk' : k < ((D.lookup T).fieldTypes n βs' τs'').length),
                        CompatType D vs[k]
                          ((D.lookup T).fieldTypes n βs' τs'')[k] := by
                    intro n hn k hk hk'
                    obtain ⟨μ, hμ, hsubμ⟩ := hhasType n hn (by
                      obtain rfl : n = nn := by
                        rw [hnn] at hn; exact (Option.some.inj hn).symm
                      exact hnnlt) k hk hk'
                    exact ⟨μ, hμ, hsubμ.toCompat hD
                      (hμ.toBC_eq ▸ (Values.WellFormed.get hwfvs.1 k hk).toBC)⟩
                  refine ⟨.adt T n? false αs τs βs' τs'' vs,
                    .adt rfl rfl hbcsub rfl (fun k _ => .refl rfl)
                      (fun n _ hn hlt τf hτf k hk hk' => by
                        subst hτf
                        exact hhasType n hn hlt k (by simpa using hk) hk')
                      (by simp),
                    .adt rfl rfl, ?_, hml, ?_, ?_, ?_⟩
                  · refine ⟨⟨hmem, by omega, by omega,
                      BC.Subtype.trans hD hwfvs.2.1 hview hbcsub,
                      nn, hnn, hnnlt, fun τf hτf => ?_⟩,
                    hwfvs.1, hwfvs.2.1, hwfτ'⟩
                    subst hτf
                    obtain ⟨hlenvf, _, _⟩ := hmatch _ rfl
                    refine ⟨by rw [hlenvf, hlenf nn], ?_, ?_⟩
                    · intro k hk hk'
                      exact hcompatType nn hnn k hk hk'
                    · intro _ k hk hk'
                      exact hhasType nn hnn hnnlt k hk hk'
                  · have h₁ := bcListWork_le_tuple τs''
                    simp only [bcValueWork,
                      BC.Value.tuple.sizeOf_spec] at h₁
                    simp only [Value.transportWork, bcValueWork,
                      BC.Value.adt.sizeOf_spec]
                    omega
                  · intro Γ' hal haltarget
                    simp only [Value.AllValidLifetimes] at hal ⊢
                    simp only [BC.Value.AllLive] at haltarget
                    refine ⟨hal.1, hal.2.1, haltarget.1, ?_,
                      hal.2.2.2.2⟩
                    intro τ hτ
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
                    exact BC.Values.AllLive.get haltarget.2 j hj
                  · intro Alpha hnone _
                    simpa only [Value.NoHardPending] using hnone
              | _ => simp_all [BC.Literal.Val.toType]
          | consAdt hsource htarget hargs hnidx hfieldTypes hlenυ hfields =>
              rename_i T n βs βs' τs' τs'' μs τf
              subst hsource
              subst htarget
              subst hfieldTypes
              clear ih hsize
              cases hto with
              | @cons _ _ _ _ αs τs _ _ vs _ hv hlenv htos hτ =>
                  injection hτ with hT hn hβ hτs hμ
                  subst hT; subst hn; subst hβ; subst hτs; subst hμ
                  subst hv
                  obtain ⟨_, hlenα, hlenτ⟩ := hargs.adt_arity
                  obtain ⟨⟨hmem, hlenβ, hlenτs, hview,
                      nn, hnn, hnnlt, hmatch⟩, hwfvs⟩ := hwf
                  obtain rfl : n = nn := Option.some.inj hnn
                  have hhasType : ∀ k (hk : k < vs.length)
                      (hk' : k < ((D.lookup T).fieldTypes n βs' τs'').length),
                      HasType D Δ Γ vs[k]
                        ((D.lookup T).fieldTypes n βs' τs'')[k] :=
                    fun k hk hk' =>
                      ⟨_, htos k hk, hfields k (by omega)⟩
                  refine ⟨.adt T (some n) false αs τs βs' τs'' vs,
                    .adt rfl rfl hargs rfl (fun k _ => .refl rfl)
                      (fun m _ hm _ τf hτf k hk hk' => by
                        injection hm with hm
                        subst hm
                        subst hτf
                        exact hhasType k (by simpa using hk) hk')
                      (by simp),
                    .adt rfl rfl, ?_, hml, ?_, ?_, ?_⟩
                  · refine ⟨⟨hmem, by omega, by omega,
                      BC.Subtype.trans hD hwfvs.2.1 hview hargs,
                      _, rfl, hnnlt, ?_⟩,
                    hwfvs.1, hwfvs.2.1, hwfτ'⟩
                    · intro τf hτf
                      subst hτf
                      refine ⟨by omega, ?_, ?_⟩
                      · intro k hk hk'
                        obtain ⟨μ, hμ, hsubμ⟩ := hhasType k hk hk'
                        exact ⟨μ, hμ, hsubμ.toCompat hD
                          (hμ.toBC_eq ▸
                            (Values.WellFormed.get hwfvs.1 k hk).toBC)⟩
                      · intro _ k hk hk'
                        exact hhasType k hk hk'
                  · have h₁ := bcListWork_le_tuple τs''
                    simp only [bcValueWork,
                      BC.Value.tuple.sizeOf_spec] at h₁
                    simp only [Value.transportWork, bcValueWork,
                      BC.Value.adt.sizeOf_spec]
                    omega
                  · intro Γ' hal haltarget
                    simp only [Value.AllValidLifetimes] at hal ⊢
                    simp only [BC.Value.AllLive] at haltarget
                    refine ⟨hal.1, hal.2.1, haltarget.1, ?_,
                      hal.2.2.2.2⟩
                    intro τ hτ
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
                    exact BC.Values.AllLive.get haltarget.2 j hj
                  · intro Alpha hnone _
                    simpa only [Value.NoHardPending] using hnone
              | _ => simp_all [BC.Literal.Val.toType]
          | cons hsource htarget hargs hlenυ hfields =>
              rename_i T n βs βs' τs' τs'' μs μs'
              subst hsource
              subst htarget
              cases hto with
              | @cons _ _ _ _ αs τs _ _ vs _ hv hlenTo htos hτ =>
                  injection hτ with hT hn hβ hτs hμ
                  subst hT; subst hn; subst hβ; subst hτs; subst hμ
                  subst hv
                  classical
                  obtain ⟨_, hlenα, hlenτ⟩ := hargs.adt_arity
                  obtain ⟨⟨hmem, hlenβ, hlenτs, hview,
                      nn, hnn, hnnlt, hmatch⟩, hwfvs⟩ := hwf
                  obtain rfl : n = nn := Option.some.inj hnn
                  have hshapeArgs :
                      τs'.map BC.Value.shape = τs''.map BC.Value.shape := by
                    have h := (hargs.toCompat hD
                      (BC.Value.WellFormed.cons_iff.mp hwfτ).1).toShape
                    simp only [BC.Value.shape] at h
                    injection h
                  have hlenf : ∀ m : Nat,
                      ((D.lookup T).fieldTypes m βs τs').length =
                        ((D.lookup T).fieldTypes m βs' τs'').length := by
                    intro m; simp [BC.TypeDecl.fieldTypes]
                  /- Each declared field type is well formed: the constructor
                     application it comes from is well formed, so the field type
                     is `Compat` with a well-formed field. -/
                  have hwfFieldSrc : ∀ k
                      (hk : k < ((D.lookup T).fieldTypes n βs τs').length),
                      BC.Value.WellFormed D Δ.toBC
                        ((D.lookup T).fieldTypes n βs τs')[k] := by
                    intro k hk
                    obtain ⟨_, ⟨_, hlenμ, hcμ⟩, hwfμs⟩ :=
                      BC.Value.WellFormed.cons_iff.mp hwfτ
                    exact (BC.Compat.wellFormed_iff hD
                      (hcμ k hk (by omega))).mpr
                      (hwfμs _ (List.getElem_mem (by omega)))
                  have hwfFieldTgt : ∀ k
                      (hk : k < ((D.lookup T).fieldTypes n βs' τs'').length),
                      BC.Value.WellFormed D Δ.toBC
                        ((D.lookup T).fieldTypes n βs' τs'')[k] := by
                    intro k hk
                    obtain ⟨_, ⟨_, hlenμ, hcμ⟩, hwfμs⟩ :=
                      BC.Value.WellFormed.cons_iff.mp hwfτ'
                    exact (BC.Compat.wellFormed_iff hD
                      (hcμ k hk (by omega))).mpr
                      (hwfμs _ (List.getElem_mem (by omega)))
                  have hshapef : ∀ m : Nat,
                      ((D.lookup T).fieldTypes m βs τs').map BC.Value.shape =
                        ((D.lookup T).fieldTypes m βs' τs'').map
                          BC.Value.shape :=
                    fun m => BC.TypeDecl.fieldTypes_shape hshapeArgs rfl
                  have hmlvs : Values.MutLoansLive Γ vs := hml
                  have build : ∀ i, (hi : i ≤ vs.length) →
                      ∃ outs : List Value,
                        outs.length = i ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          Subtype D Δ Γ
                            (Λ ∪ (Value.tuple (outs.take j)).loanSet)
                            (vs.get ⟨j, by omega⟩)
                            (outs.get ⟨j, hjOut⟩)) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          ToBC (outs.get ⟨j, hjOut⟩)
                            (μs'.get ⟨j, by omega⟩)) ∧
                        Values.WellFormed D Δ Γ outs ∧
                        Values.MutLoansLive Γ outs ∧
                        Values.transportWork outs ≤
                          Values.transportWork (vs.take i) +
                            bcListWork (μs'.take i) ∧
                        (∀ {Γ' : LftCtx},
                          Values.AllValidLifetimes Γ' vs →
                          BC.Values.AllLive Γ' μs' →
                          Values.AllValidLifetimes Γ' outs) ∧
                        (∀ (Alpha : Finset Lifetime),
                          Values.NoHardPending Alpha vs →
                          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                          Values.NoHardPending Alpha outs) := by
                    intro i hi
                    induction i with
                    | zero =>
                        exact ⟨[], rfl, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), trivial, trivial,
                          by simp [Values.transportWork, bcListWork],
                          (fun _ _ => trivial),
                          (fun _ _ _ => trivial)⟩
                    | succ i ihi =>
                        have hiElem : i < vs.length := by omega
                        have hiTarget : i < μs'.length := by omega
                        obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                            hwfOut, hmlOut, hworkOut, hvalidOut,
                            hcleanOut⟩ := ihi (by omega)
                        have hΛi :
                            vs[i].loanSet ⊆
                              Λ ∪ (Value.tuple outs).loanSet := by
                          intro ℓ hℓ
                          exact Finset.mem_union_left _
                            (hΛ (loanSet_get_subset_tuple vs i hiElem hℓ))
                        obtain ⟨out, hsubOut, htoOut, hwfOne, hmlOne,
                            hworkOne, hvalidOne, hcleanOne⟩ :=
                          ih.1 hΓ hΛi (htos i hiElem)
                            (Values.WellFormed.get hwfvs.1 i hiElem)
                            (Values.MutLoansLive.get hmlvs i hiElem)
                            (hfields i (by omega)) (by
                              have hvWork :=
                                Values.transportWork_get_le vs i hiElem
                              have hτSize :=
                                BC.Values.getElem_sizeOf_lt μs' i hiTarget
                              simp only [Value.transportWork,
                                bcValueWork,
                                BC.Value.cons.sizeOf_spec] at hsize ⊢
                              omega)
                        refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
                          Values.WellFormed.append_one hwfOut hwfOne,
                          Values.MutLoansLive.append_one hmlOut hmlOne,
                          ?_, ?_, ?_⟩
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert hsubsOut j hji (by omega) using 1
                            · rw [List.take_append_of_le_length (by omega)]
                            · simp only [List.get_eq_getElem]
                              exact List.getElem_append_left (by omega)
                          · have hjiEq : j = i := by omega
                            subst j
                            have htakeOut : outs.take i = outs :=
                              (List.take_eq_self_iff outs).mpr (by omega)
                            simpa [hlenOut, htakeOut,
                              List.take_append_of_le_length
                                (show i ≤ outs.length by omega)] using
                              hsubOut
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert htosOut j hji (by omega) using 1
                            simp only [List.get_eq_getElem]
                            exact List.getElem_append_left (by omega)
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using htoOut
                        · have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          have htakeTargets :
                              μs'.take (i + 1) =
                                μs'.take i ++ [μs'[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiTarget]
                            rfl
                          rw [Values.transportWork_append_one,
                            htakeVs, htakeTargets,
                            Values.transportWork_append_one,
                            bcListWork_append_one]
                          omega
                        · intro Γ' hal htarget
                          exact Values.AllValidLifetimes.append_one
                            (hvalidOut hal htarget)
                            (hvalidOne
                              (Values.AllValidLifetimes.get hal i hiElem)
                              (BC.Values.AllLive.get htarget i hiTarget))
                        · intro Alpha hnone hdead
                          exact Values.NoHardPending.append_one
                            (hcleanOut Alpha hnone hdead)
                            (hcleanOne Alpha
                              (Values.NoHardPending.get hnone i hiElem)
                              hdead)
                  obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                      hwfOut, hmlOut, hworkOut, hvalidOut,
                      hcleanOut⟩ := build vs.length (by omega)
                  have htakeVs : vs.take vs.length = vs :=
                    (List.take_eq_self_iff vs).mpr (by omega)
                  have htakeTargets : μs'.take vs.length = μs' :=
                    (List.take_eq_self_iff μs').mpr (by omega)
                  rw [htakeVs, htakeTargets] at hworkOut
                  have hbcWork := bcListWork_le_sizeOf μs'
                  have hsubs : ∀ k (hk : k < vs.length),
                      Subtype D Δ Γ
                        ((Λ ∪ (Value.tuple
                            (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
                          (Value.tuple (outs.take k)).loanSet)
                        vs[k] (outs[k]'(by omega)) := by
                    intro k hk
                    apply Subtype.antiLoanSet
                      (hsub := hsubsOut k hk (by omega))
                    intro ℓ hℓ
                    simp only [Finset.mem_union] at hℓ ⊢
                    rcases hℓ with (hbase | hprefix)
                    · rcases hbase with hbase | hother
                      · exact Or.inl hbase
                      · exact Or.inl (hΛ (tupleLoanSet_mono
                          (fun w hw => by
                            simp only [List.mem_append] at hw
                            rcases hw with hw | hw
                            · exact List.mem_of_mem_take hw
                            · exact List.mem_of_mem_drop hw)
                          hother))
                    · exact Or.inr hprefix
                  have hcompatOut : ∀ k (hk : k < outs.length)
                      (hk' : k < ((D.lookup T).fieldTypes n βs' τs'').length),
                      CompatType D outs[k]
                        ((D.lookup T).fieldTypes n βs' τs'')[k] := by
                    intro k hk hk'
                    have hkv : k < vs.length := by omega
                    obtain ⟨_, hcompat, _⟩ := hmatch _ rfl
                    obtain ⟨μ, hμ, hμc⟩ :=
                      hcompat k (by omega) (by rw [hlenf n]; exact hk')
                    rw [← hμ.toBC_eq] at hμc
                    refine ⟨outs[k].toBC, ToBC.total
                      (Value.WellFormed.consIndexed _
                        (Values.WellFormed.get hwfOut k hk)), ?_⟩
                    have hshapeOut :
                        outs[k].toBC.shape = vs[k].toBC.shape :=
                      ((hsubs k hkv).toBC_shape).symm
                    have hshapeField :=
                      BC.Values.shape_map_getElem (hshapef n) k
                        (by rw [hlenf n]; exact hk') hk'
                    exact BC.Compat.trans
                      (BC.Compat.ofShape
                        (Values.WellFormed.get hwfOut k hk).toBC
                        (Values.WellFormed.get hwfvs.1 k hkv).toBC hshapeOut)
                      (BC.Compat.trans hμc
                        (BC.Compat.ofShape
                          (hwfFieldSrc k (by rw [hlenf n]; exact hk'))
                          (hwfFieldTgt k hk') hshapeField))
                  refine ⟨.adt T (some n) true αs τs βs' τs'' outs,
                    .adt rfl rfl hargs (by omega) (fun k hk => hsubs k hk)
                      (by simp) (by simp),
                    .cons rfl (by omega)
                      (fun k hk => htosOut k (by omega) (by omega)) rfl,
                    ?_, hmlOut, ?_, ?_, ?_⟩
                  · refine ⟨⟨hmem, by omega, by omega,
                      BC.Subtype.trans hD hwfvs.2.1 hview hargs,
                      _, rfl, hnnlt, ?_⟩,
                    hwfOut, hwfvs.2.1,
                    (BC.Value.WellFormed.cons_iff.mp hwfτ').1⟩
                    intro τf hτf
                    subst hτf
                    obtain ⟨hlenvf, _, _⟩ := hmatch _ rfl
                    exact ⟨by rw [hlenOut, hlenvf, hlenf n], hcompatOut,
                      by simp⟩
                  · have h₁ := bcListWork_le_sizeOf τs''
                    simp only [Value.transportWork, bcValueWork,
                      BC.Value.cons.sizeOf_spec]
                    omega
                  · intro Γ' hal haltarget
                    simp only [Value.AllValidLifetimes] at hal ⊢
                    simp only [BC.Value.AllLive] at haltarget
                    refine ⟨hal.1, hal.2.1, haltarget.1, ?_, ?_⟩
                    · intro τ hτ
                      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
                      exact BC.Values.AllLive.get haltarget.2.1 j hj
                    · exact hvalidOut hal.2.2.2.2 haltarget.2.2
                  · intro Alpha hnone hdead
                    exact hcleanOut Alpha hnone hdead
              | _ => simp_all [BC.Literal.Val.toType]
          | adtStruct hsource htarget hone hargs hfieldTypes hlenυ hfields =>
              rename_i T βs βs' τs' τs'' μs τf
              subst hsource
              subst htarget
              subst hfieldTypes
              cases hto with
              | @adt _ _ _ n? αs τs _ _ vs hv hτ =>
                  injection hτ with hT hβ hτs
                  subst hT; subst hβ; subst hτs
                  subst hv
                  classical
                  obtain ⟨hlenα, hlenτ, hlft, hargsV⟩ := hargs.adt_inv
                  obtain ⟨⟨hmem, hlenβ, hlenτs, hview,
                      nn, hnn, hnnlt, hmatch⟩, hwfvs⟩ := hwf
                  -- `T` has a single constructor, so the value carries index `0`
                  obtain rfl : nn = 0 := by omega
                  subst hnn
                  obtain ⟨hlenvf, hcompatvs, hhasvs⟩ := hmatch _ rfl
                  have hokf : BC.SubstWfOk D (D.lookup T) Δ.toBC τs' τs'' :=
                    ⟨hD, hlenτs.symm, hlenτs.symm.trans hlenτ,
                      (BC.Value.WellFormed.adt_iff.mp hwfτ).2,
                      (BC.Value.WellFormed.adt_iff.mp
                        (BC.Value.WellFormed.cons_iff.mp hwfτ').1).2,
                      List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
                        simp only [List.length_map] at h₀ h₁
                        simp only [List.getElem_map]
                        exact (hargsV i h₀ (by omega)).toShape)⟩
                  have hfsub :
                      ∀ k (hk : k < ((D.lookup T).fieldTypes 0 βs τs').length),
                      BC.Subtype D Δ.toBC Γ
                        ((D.lookup T).fieldTypes 0 βs τs')[k]
                        (((D.lookup T).fieldTypes 0 βs' τs'')[k]'(by
                          simpa only [BC.TypeDecl.fieldTypes,
                            List.length_map] using hk)) :=
                    BC.TypeDecl.fieldTypes_subtype (hD.consistent T)
                      (hD.wfVarianceCond T) (hD.wellFormedCtors T) hokf
                      hlenα
                      (fun i hi => hlft i hi (by omega)) hlenτ
                      (fun j hj => hargsV j hj (by omega))
                  have hlenf : ∀ m : Nat,
                      ((D.lookup T).fieldTypes m βs τs').length =
                        ((D.lookup T).fieldTypes m βs' τs'').length := by
                    intro m; simp [BC.TypeDecl.fieldTypes]
                  have hlenvs : vs.length = μs.length := by
                    rw [hlenvf]; exact hlenυ
                  -- the BC subtyping each field value must follow
                  have hfieldSub : ∀ k (hk : k < vs.length),
                      ∃ σ, ToBC vs[k] σ ∧
                        BC.Subtype D Δ.toBC Γ σ (μs[k]'(by omega)) := by
                    intro k hk
                    obtain ⟨σ, hσ, hσsub⟩ :=
                      hhasvs rfl k hk (by omega)
                    -- `Subtype-Adt-Struct` now states its field premise at the
                    -- *source* arguments, which are exactly the ones the value's
                    -- well-formedness supplies, so no variance transport is
                    -- needed here any more
                    refine ⟨σ, hσ, BC.Subtype.trans hD
                      (hσ.toBC_eq ▸ (Values.WellFormed.get hwfvs.1 k hk).toBC)
                      hσsub (hfields k (by omega))⟩
                  have hmlvs : Values.MutLoansLive Γ vs := hml
                  have build : ∀ i, (hi : i ≤ vs.length) →
                      ∃ outs : List Value,
                        outs.length = i ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          Subtype D Δ Γ
                            (Λ ∪ (Value.tuple (outs.take j)).loanSet)
                            (vs.get ⟨j, by omega⟩)
                            (outs.get ⟨j, hjOut⟩)) ∧
                        (∀ j (hj : j < i) (hjOut : j < outs.length),
                          ToBC (outs.get ⟨j, hjOut⟩)
                            (μs.get ⟨j, by omega⟩)) ∧
                        Values.WellFormed D Δ Γ outs ∧
                        Values.MutLoansLive Γ outs ∧
                        Values.transportWork outs ≤
                          Values.transportWork (vs.take i) +
                            bcListWork (μs.take i) ∧
                        (∀ {Γ' : LftCtx},
                          Values.AllValidLifetimes Γ' vs →
                          BC.Values.AllLive Γ' μs →
                          Values.AllValidLifetimes Γ' outs) ∧
                        (∀ (Alpha : Finset Lifetime),
                          Values.NoHardPending Alpha vs →
                          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                          Values.NoHardPending Alpha outs) := by
                    intro i hi
                    induction i with
                    | zero =>
                        exact ⟨[], rfl, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), trivial, trivial,
                          by simp [Values.transportWork, bcListWork],
                          (fun _ _ => trivial),
                          (fun _ _ _ => trivial)⟩
                    | succ i ihi =>
                        have hiElem : i < vs.length := by omega
                        have hiTarget : i < μs.length := by omega
                        obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                            hwfOut, hmlOut, hworkOut, hvalidOut,
                            hcleanOut⟩ := ihi (by omega)
                        have hΛi :
                            vs[i].loanSet ⊆
                              Λ ∪ (Value.tuple outs).loanSet := by
                          intro ℓ hℓ
                          exact Finset.mem_union_left _
                            (hΛ (loanSet_get_subset_tuple vs i hiElem hℓ))
                        obtain ⟨σ, hσ, hσsub⟩ := hfieldSub i hiElem
                        obtain ⟨out, hsubOut, htoOut, hwfOne, hmlOne,
                            hworkOne, hvalidOne, hcleanOne⟩ :=
                          ih.1 hΓ hΛi hσ
                            (Values.WellFormed.get hwfvs.1 i hiElem)
                            (Values.MutLoansLive.get hmlvs i hiElem)
                            hσsub (by
                              have hvWork :=
                                Values.transportWork_get_le vs i hiElem
                              have hτSize :=
                                BC.Values.getElem_sizeOf_lt μs i hiTarget
                              simp only [Value.transportWork,
                                bcValueWork,
                                BC.Value.cons.sizeOf_spec] at hsize ⊢
                              omega)
                        refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
                          Values.WellFormed.append_one hwfOut hwfOne,
                          Values.MutLoansLive.append_one hmlOut hmlOne,
                          ?_, ?_, ?_⟩
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert hsubsOut j hji (by omega) using 1
                            · rw [List.take_append_of_le_length (by omega)]
                            · simp only [List.get_eq_getElem]
                              exact List.getElem_append_left (by omega)
                          · have hjiEq : j = i := by omega
                            subst j
                            have htakeOut : outs.take i = outs :=
                              (List.take_eq_self_iff outs).mpr (by omega)
                            simpa [hlenOut, htakeOut,
                              List.take_append_of_le_length
                                (show i ≤ outs.length by omega)] using
                              hsubOut
                        · intro j hj hjOut
                          by_cases hji : j < i
                          · convert htosOut j hji (by omega) using 1
                            simp only [List.get_eq_getElem]
                            exact List.getElem_append_left (by omega)
                          · have hjiEq : j = i := by omega
                            subst j
                            simpa [hlenOut] using htoOut
                        · have htakeVs :
                              vs.take (i + 1) = vs.take i ++ [vs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiElem]
                            rfl
                          have htakeTargets :
                              μs.take (i + 1) = μs.take i ++ [μs[i]] := by
                            rw [List.take_add_one,
                              List.getElem?_eq_getElem hiTarget]
                            rfl
                          rw [Values.transportWork_append_one,
                            htakeVs, htakeTargets,
                            Values.transportWork_append_one,
                            bcListWork_append_one]
                          omega
                        · intro Γ' hal htarget
                          exact Values.AllValidLifetimes.append_one
                            (hvalidOut hal htarget)
                            (hvalidOne
                              (Values.AllValidLifetimes.get hal i hiElem)
                              (BC.Values.AllLive.get htarget i hiTarget))
                        · intro Alpha hnone hdead
                          exact Values.NoHardPending.append_one
                            (hcleanOut Alpha hnone hdead)
                            (hcleanOne Alpha
                              (Values.NoHardPending.get hnone i hiElem)
                              hdead)
                  obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                      hwfOut, hmlOut, hworkOut, hvalidOut,
                      hcleanOut⟩ := build vs.length (by omega)
                  have htakeVs : vs.take vs.length = vs :=
                    (List.take_eq_self_iff vs).mpr (by omega)
                  have htakeTargets : μs.take vs.length = μs :=
                    (List.take_eq_self_iff μs).mpr (by omega)
                  rw [htakeVs, htakeTargets] at hworkOut
                  have hbcWork := bcListWork_le_sizeOf μs
                  have hsubs : ∀ k (hk : k < vs.length),
                      Subtype D Δ Γ
                        ((Λ ∪ (Value.tuple
                            (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
                          (Value.tuple (outs.take k)).loanSet)
                        vs[k] (outs[k]'(by omega)) := by
                    intro k hk
                    apply Subtype.antiLoanSet
                      (hsub := hsubsOut k hk (by omega))
                    intro ℓ hℓ
                    simp only [Finset.mem_union] at hℓ ⊢
                    rcases hℓ with (hbase | hprefix)
                    · rcases hbase with hbase | hother
                      · exact Or.inl hbase
                      · exact Or.inl (hΛ (tupleLoanSet_mono
                          (fun w hw => by
                            simp only [List.mem_append] at hw
                            rcases hw with hw | hw
                            · exact List.mem_of_mem_take hw
                            · exact List.mem_of_mem_drop hw)
                          hother))
                    · exact Or.inr hprefix
                  have hcompatOut : ∀ k (hk : k < outs.length)
                      (hk' : k < ((D.lookup T).fieldTypes 0 βs' τs'').length),
                      CompatType D outs[k]
                        ((D.lookup T).fieldTypes 0 βs' τs'')[k] := by
                    intro k hk hk'
                    have hkv : k < vs.length := by omega
                    obtain ⟨μ, hμ, hμc⟩ :=
                      hcompatvs k (by omega) (by rw [hlenf 0]; exact hk')
                    rw [← hμ.toBC_eq] at hμc
                    refine ⟨outs[k].toBC, ToBC.total
                      (Value.WellFormed.consIndexed _
                        (Values.WellFormed.get hwfOut k hk)), ?_⟩
                    have hshapeOut :
                        outs[k].toBC.shape = vs[k].toBC.shape :=
                      ((hsubs k hkv).toBC_shape).symm
                    have hwfvk : BC.Value.WellFormed D Δ.toBC vs[k].toBC :=
                      (Values.WellFormed.get hwfvs.1 k hkv).toBC
                    exact BC.Compat.trans
                      (BC.Compat.ofShape
                        (Values.WellFormed.get hwfOut k hk).toBC
                        hwfvk hshapeOut)
                      (BC.Compat.trans hμc
                        ((hfsub k (by rw [hlenf 0]; exact hk')).toCompat hD
                          ((BC.Compat.wellFormed_iff hD hμc).mp hwfvk)))
                  refine ⟨.adt T (some 0) true αs τs βs' τs'' outs,
                    .adt rfl rfl hargs (by omega) (fun k hk => hsubs k hk)
                      (by simp) (by simp),
                    .cons rfl (by omega)
                      (fun k hk => htosOut k (by omega) (by omega)) rfl,
                    ?_, hmlOut, ?_, ?_, ?_⟩
                  · refine ⟨⟨hmem, by omega, by omega,
                      BC.Subtype.trans hD hwfvs.2.1 hview hargs,
                      0, rfl, by omega, ?_⟩,
                    hwfOut, hwfvs.2.1,
                    (BC.Value.WellFormed.cons_iff.mp hwfτ').1⟩
                    intro τf' hτf'
                    subst hτf'
                    exact ⟨by rw [hlenOut, hlenvf, hlenf 0], hcompatOut,
                      by simp⟩
                  · have h₁ := bcListWork_le_sizeOf τs''
                    simp only [Value.transportWork, bcValueWork,
                      BC.Value.cons.sizeOf_spec]
                    omega
                  · intro Γ' hal haltarget
                    simp only [Value.AllValidLifetimes] at hal ⊢
                    simp only [BC.Value.AllLive] at haltarget
                    refine ⟨hal.1, hal.2.1, haltarget.1, ?_, ?_⟩
                    · intro τ hτ
                      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
                      exact BC.Values.AllLive.get haltarget.2.1 j hj
                    · exact hvalidOut hal.2.2.2.2 haltarget.2.2
                  · intro Alpha hnone hdead
                    exact hcleanOut Alpha hnone hdead
              | _ => simp_all [BC.Literal.Val.toType]
        · intro Γ Λ₀ Λ v τ τs hΓ hΛ₀ hΛ hto hwf hml hseq hsize
          cases τs with
          | nil =>
              exact ⟨v, rfl, hto, hwf, hml,
                ⟨by simp [bcListWork],
                  fun hal _ => hal,
                  fun _ hnone _ => hnone⟩⟩
          | cons τ' τs =>
              obtain ⟨v₁, hsub₁, hto₁, hwf₁, hml₁, hwork₁,
                  hvalid₁, hclean₁⟩ :=
                ih.1 hΓ hΛ hto hwf hml hseq.1 (by
                  simp only [bcListWork, List.length_cons] at hsize
                  omega)
              have hsub₁Base : Subtype D Δ Γ Λ₀ v v₁ :=
                hsub₁.antiLoanSet hΛ₀
              have hΛ₀Next :
                  Λ₀ ∪ v.loanSet ⊆ Λ ∪ v₁.loanSet :=
                Finset.union_subset
                  (Finset.Subset.trans hΛ₀ Finset.subset_union_left)
                  (Finset.Subset.trans hΛ Finset.subset_union_left)
              have hΛNext : v₁.loanSet ⊆ Λ ∪ v₁.loanSet :=
                Finset.subset_union_right
              obtain ⟨v_f, hrest, hto_f, hwf_f, hml_f, hwork_f,
                  hvalid_f, hclean_f⟩ :=
                ih.2 hΓ hΛ₀Next hΛNext hto₁ hwf₁ hml₁ hseq.2 (by
                  simp only [bcListWork, List.length_cons] at hsize
                  omega)
              exact ⟨v_f, ⟨v₁, hsub₁Base, hto₁, hrest⟩,
                hto_f, hwf_f, hml_f, ⟨by
                  simp only [bcListWork] at hwork_f ⊢
                  omega,
                fun hal hall => by
                  have hv₁ := hvalid₁ hal (hall τ' (by simp))
                  exact hvalid_f hv₁ (by
                    intro t ht
                    exact hall t (by simp [ht])),
                fun Alpha hnone hdead =>
                  hclean_f Alpha
                    (hclean₁ Alpha hnone hdead) hdead⟩⟩
  constructor
  · obtain ⟨v', hsub', hto', hwf', hml', hwork', hvalid',
      hclean'⟩ :=
    (key (v.transportWork + bcValueWork τ' + 1)).1
      (Λ := Λ) hΓ hΛ hto hwf hml hsub (by omega)
    exact ⟨v', hsub', hto', hwf', hml', hwork', hvalid',
      hclean'⟩
  · intro Λ₀ τs hΛ₀ hseq
    obtain ⟨v', hseq', hto', hwf', hml', hwork', hvalid',
        hclean'⟩ :=
      (key (v.transportWork + bcListWork τs + τs.length + 1)).2
        hΓ hΛ₀ hΛ hto hwf hml hseq (by omega)
    exact ⟨v', hseq', hto', hwf', hml', hwork', hvalid',
      hclean'⟩
theorem transportSubtypeBackward {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {v : Value} {τ τ' : BC.Value}
    (hD : D.WellFormed)
    (hΓ : LftCtxWellFormed Γ)
    (hΛ : v.loanSet ⊆ Λ)
    (hml : v.MutLoansLive Γ)
    (hwf : v.WellFormed D Δ Γ)
    (hto : ToBC v τ)
    (hsub : BC.Subtype D Δ.toBC Γ τ τ') :
    ∃ v', Subtype D Δ Γ Λ v v' ∧ ToBC v' τ' := by
  obtain ⟨v', hsub', hto', hwf', hml', hwork', hvalid',
      hclean'⟩ :=
    (transportSubtypeBackwardCore hD hΓ hΛ hml hwf hto hsub).1
  exact ⟨v', hsub', hto'⟩

theorem transportSubtypeSequenceBackward {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ₀ Λ : Finset LoanId}
    {v : Value} {τ : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hΓ : LftCtxWellFormed Γ)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hml : v.MutLoansLive Γ)
    (hwf : v.WellFormed D Δ Γ)
    (hto : ToBC v τ)
    (hseq : subtypeSequence D Δ Γ τ τs) :
    ∃ v', subtypedValSequence D Δ Γ Λ₀ v τs v' ∧
      ToBC v' (latestFuture τ τs) ∧
      v'.WellFormed D Δ Γ ∧ v'.MutLoansLive Γ ∧
      v'.transportWork ≤ v.transportWork + bcListWork τs ∧
      (∀ {Γ' : LftCtx}, v.AllValidLifetimes Γ' →
        (∀ τ' ∈ τs, BC.Value.AllLive Γ' τ') →
        v'.AllValidLifetimes Γ') ∧
      (∀ (Alpha : Finset Lifetime),
        v.NoHardPending Alpha →
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.NoHardPending Alpha) :=
  (transportSubtypeBackwardCore hD hΓ hΛ hml hwf hto
    (BC.Subtype.refl' τ)).2 hΛ₀ hseq
end BorrowCheck.LLBCA
