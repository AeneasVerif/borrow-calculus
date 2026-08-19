import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
import BorrowCheck.LLBCA.Proofs.Typing.SubtypeTrans
import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture
import BorrowCheck.LLBCA.Proofs.Typing.SizedValue
import BorrowCheck.BC.Proofs.KillLifetimes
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
    {Γ Γ' : LftCtx} {Λ : Finset LoanId} {v : Value} {τ τ' : BC.Value}
    {k : Nat}
    (hD : D.WellFormed)
    (hΓ : LftCtxWellFormed Γ)
    (hclosed : BC.LftCtx.UpClosed Γ Γ')
    (hlive : ∀ x : Lifetime, BC.LftLive Γ x → BC.LftLive Γ' x)
    (hΛ : v.loanSet ⊆ Λ)
    (hml : v.MutLoansLive Γ)
    (hwf : v.WellFormed D Δ Γ)
    (hk : v.SizedLe D Δ Γ k)
    (hvalid : v.AllValidLifetimes Γ')
    (hto : ToBC v τ)
    (hallτ' : BC.Value.AllLive Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ τ τ') :
    (∃ v', Subtype D Δ Γ Λ v v' ∧ ToBC v' τ' ∧
      v'.WellFormed D Δ Γ ∧ v'.MutLoansLive Γ ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        v.NoHardPending Alpha →
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.NoHardPending Alpha)) ∧
    (∀ {Λ₀ : Finset LoanId} {τs : List BC.Value},
      Λ₀ ⊆ Λ →
      (∀ σ ∈ τs, BC.Value.AllLive Γ' σ) →
      subtypeSequence D Δ Γ τ τs →
      ∃ v', subtypedValSequence D Δ Γ Λ₀ v τs v' ∧
        ToBC v' (latestFuture τ τs) ∧
        v'.WellFormed D Δ Γ ∧ v'.MutLoansLive Γ ∧
        v'.AllValidLifetimes Γ' ∧
        (∀ (Alpha : Finset Lifetime),
          v.NoHardPending Alpha →
          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
          v'.NoHardPending Alpha)) := by
  have key : ∀ n,
      (∀ {Γ Γ' : LftCtx} {Λ : Finset LoanId} {v : Value}
        {τ τ' : BC.Value} {k ds : Nat},
        LftCtxWellFormed Γ →
        BC.LftCtx.UpClosed Γ Γ' →
        (∀ x : Lifetime, BC.LftLive Γ x → BC.LftLive Γ' x) →
        v.loanSet ⊆ Λ →
        ToBC v τ → v.WellFormed D Δ Γ →
        v.MutLoansLive Γ →
        v.SizedLe D Δ Γ k →
        v.AllValidLifetimes Γ' →
        BC.Value.AllLive Γ' τ' →
        BC.SubtypeH D Δ.toBC ds Γ τ τ' →
        k + ds < n →
        ∃ v', Subtype D Δ Γ Λ v v' ∧ ToBC v' τ' ∧
          v'.WellFormed D Δ Γ ∧ v'.MutLoansLive Γ ∧
          v'.SizedLe D Δ Γ (k + ds) ∧
          v'.AllValidLifetimes Γ' ∧
          (∀ (Alpha : Finset Lifetime),
            v.NoHardPending Alpha →
            (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
            v'.NoHardPending Alpha)) ∧
      (∀ {Γ Γ' : LftCtx} {Λ₀ Λ : Finset LoanId}
        {v : Value} {τ : BC.Value} {τs : List BC.Value} {k s : Nat},
        LftCtxWellFormed Γ →
        BC.LftCtx.UpClosed Γ Γ' →
        (∀ x : Lifetime, BC.LftLive Γ x → BC.LftLive Γ' x) →
        Λ₀ ⊆ Λ →
        v.loanSet ⊆ Λ →
        ToBC v τ → v.WellFormed D Δ Γ →
        v.MutLoansLive Γ →
        v.SizedLe D Δ Γ k →
        v.AllValidLifetimes Γ' →
        (∀ σ ∈ τs, BC.Value.AllLive Γ' σ) →
        subtypeSeqH D Δ Γ s τ τs →
        k + s < n →
        ∃ v', subtypedValSequence D Δ Γ Λ₀ v τs v' ∧
          ToBC v' (latestFuture τ τs) ∧
          v'.WellFormed D Δ Γ ∧ v'.MutLoansLive Γ ∧
          v'.SizedLe D Δ Γ (k + s) ∧
          v'.AllValidLifetimes Γ' ∧
          (∀ (Alpha : Finset Lifetime),
            v.NoHardPending Alpha →
            (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
            v'.NoHardPending Alpha)) := by
    intro n
    induction n with
    | zero =>
        constructor
        · intro Γ Γ' Λ v τ τ' k ds hΓ hclosed hlive hΛ hto hwf hml hk hvalid
            hallτ' hsub hsize
          omega
        · intro Γ Γ' Λ₀ Λ v τ τs k s hΓ hclosed hlive hΛ₀ hΛ hto hwf hml hk
            hvalid hallτs hseq hsize
          omega
    | succ n ih =>
        constructor
        · intro Γ Γ' Λ v τ τ' k ds hΓ hclosed hlive hΛ hto hwf hml hk hvalid
            hallτ' hsub hsize
          /- The BC types at both ends of the subtyping derivation are well
             formed: `τ` because it is the conversion of the well-formed source
             value, `τ'` because subtyping preserves well-formedness. -/
          have hwfτ : BC.Value.WellFormed D Δ.toBC τ := hto.toBC_eq ▸ hwf.toBC
          have hwfτ' : BC.Value.WellFormed D Δ.toBC τ' :=
            (BC.Subtype.wellFormed_compat hD hsub.toSubtype).1.mp hwfτ
          /- The source type is live wherever the source value is valid. -/
          have hallτ : BC.Value.AllLive Γ' τ := toBC_allLive hvalid hto
          cases hsub with
          | lit he₀ he₁ =>
              subst he₀
              subst he₁
              exact ⟨v, .refl rfl, hto, hwf, hml, hk.mono (by omega), hvalid,
                fun _ hnone _ => hnone⟩
          | var he₀ he₁ =>
              subst he₀
              subst he₁
              exact ⟨v, .refl rfl, hto, hwf, hml, hk.mono (by omega), hvalid,
                fun _ hnone _ => hnone⟩
          | transRule h₀ h₁ =>
              /- **The composite case.**  The intermediate type is introduced out
                 of thin air by `Subtype-Trans`, so nothing is known about its
                 lifetimes.  Replace it by its `killOutside Γ'` image, which is
                 live in `Γ'` by construction; `BC.SubtypeH.killRel` moves both
                 halves of the derivation across **at unchanged size**, which is
                 what keeps the measure `k + ds` decreasing. -/
              rename_i m ds₀ ds₁
              have hwfm : BC.Value.WellFormed D Δ.toBC m :=
                (BC.Subtype.wellFormed_compat hD h₀.toSubtype).1.mp hwfτ
              have hwfm' : BC.Value.WellFormed D Δ.toBC (m.killOutside Γ') :=
                BC.Value.wellFormed_killOutside hD hwfm
              have hrel : BC.KillRel Γ' m (m.killOutside Γ') :=
                BC.KillRel.killOutside Γ' m
              have hallm : BC.Value.AllLive Γ' (m.killOutside Γ') :=
                BC.KillRel.allLive hrel
              have h₀' : BC.SubtypeH D Δ.toBC ds₀ Γ τ (m.killOutside Γ') :=
                BC.SubtypeH.killRel hD h₀ hclosed hlive hwfτ hwfm hwfτ hwfm'
                  (BC.KillRel.of_allLive hallτ) hrel
              have h₁' : BC.SubtypeH D Δ.toBC ds₁ Γ (m.killOutside Γ') τ' :=
                BC.SubtypeH.killRel hD h₁ hclosed hlive hwfm hwfτ' hwfm' hwfτ'
                  hrel (BC.KillRel.of_allLive hallτ')
              obtain ⟨v_m, hsub₀, hto_m, hwf_m, hml_m, hk_m, hvalid_m,
                  hclean_m⟩ :=
                ih.1 hΓ hclosed hlive hΛ hto hwf hml hk hvalid hallm h₀'
                  (by omega)
              obtain ⟨v', hsub₁, hto', hwf', hml', hk', hvalid', hclean'⟩ :=
                ih.1 (Λ := Λ ∪ v_m.loanSet) hΓ hclosed hlive
                  Finset.subset_union_right hto_m hwf_m hml_m hk_m hvalid_m
                  hallτ' h₁' (by omega)
              have hsubset : Λ ∪ v.loanSet ⊆ Λ ∪ v_m.loanSet :=
                Finset.union_subset Finset.subset_union_left
                  (Finset.Subset.trans hΛ Finset.subset_union_left)
              exact ⟨v', .transRule hsub₀ (Subtype.antiLoanSet hsubset hsub₁),
                hto', hwf', hml', hk'.mono (by omega), hvalid',
                fun Alpha hnone hdead =>
                  hclean' Alpha (hclean_m Alpha hnone hdead) hdead⟩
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
                hk.mono (by omega), hvalid,
                fun _ hnone _ => hnone⟩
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
                hk.mono (by omega),
                ⟨hallτ'.1, hallτ'.2.1, hallτ'.2.2, hvalid⟩,
                fun _ hnone _ => hnone⟩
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
                hk.mono (by omega), ⟨hallτ'.1, hallτ'.2, hvalid⟩,
                fun _ hnone _ => hnone⟩
          | mutLoanRight hsource htarget hinner hforget =>
              subst hsource
              subst htarget
              rename_i α τ_inner ds_inner
              cases α with
              | none =>
                  obtain ⟨v', hsubV, hto', hwf', hml', hk',
                      hvalid', hclean'⟩ :=
                    ih.1 hΓ hclosed hlive hΛ hto hwf hml hk hvalid hallτ'.2
                      hinner (by omega)
                  exact ⟨.fakeMutLoan none v',
                    .fakeMutLoanRight rfl rfl hsubV,
                    .fakeMutLoan rfl hto' rfl, hwf', hml',
                    hk'.mono (by omega), ⟨trivial, hvalid'⟩,
                    fun Alpha hnone hdead =>
                      hclean' Alpha hnone hdead⟩
              | some α =>
                  by_cases hlv : BC.LftLive Γ α
                  · have hforgetV : Forgettable D Δ Γ true v :=
                      transportForgettableBackward hD hwf hto hforget
                    exact ⟨.virtualMutLoan α α v _ [],
                      .virtualMutLoanRight rfl rfl hlv
                        (.refl rfl)
                        hforgetV hto hinner.toSubtype trivial,
                      .virtualMutLoan rfl rfl,
                      ⟨hwf, BC.LftLe.refl rfl,
                        ⟨τ, hto, hinner.toSubtype⟩, trivial, hforgetV,
                        BC.Value.WellFormed.mutLoan_iff.mp hwfτ',
                        by simp⟩, hml,
                      ⟨k, 0, 0, hk,
                        fun hd => absurd hlv (hΓ.not_live_of_dead hd),
                        .nil, by omega⟩,
                      ⟨hallτ'.1, hallτ'.1, hvalid, hallτ'.2, by simp⟩,
                      fun Alpha hnone hdead =>
                        have hαnot : α ∉ Alpha := fun hα =>
                          hΓ.not_live_of_dead (hdead α hα) hlv
                        ⟨hαnot, hαnot, hnone⟩⟩
                  · have hdead : BC.LftDead Γ (some α) := .mem hlv
                    have hinner' :=
                      hinner.mono (BC.Ctx.Le.kill_dead_reverse hdead)
                    obtain ⟨v', hsubV, hto', hwf', hml', hk',
                        hvalid', hclean'⟩ :=
                      ih.1 hΓ hclosed hlive hΛ hto hwf hml hk hvalid hallτ'.2
                        hinner' (by omega)
                    exact ⟨.fakeMutLoan (some α) v',
                      .fakeMutLoanRight rfl rfl hsubV,
                      .fakeMutLoan rfl hto' rfl, hwf', hml',
                      hk'.mono (by omega), ⟨hallτ'.1, hvalid'⟩,
                      fun Alpha hnone hdead =>
                        hclean' Alpha hnone hdead⟩
          | mutLoanSame hsource htarget hinner =>
              subst hsource
              subst htarget
              obtain ⟨v', hsubV, hto', hwf', hml', hk',
                  hvalid', hclean'⟩ :=
                ih.1 hΓ hclosed hlive hΛ hto hwf hml hk hvalid hallτ'.2 hinner
                  (by omega)
              exact ⟨.fakeMutLoan _ v',
                .fakeMutLoanRight rfl rfl hsubV,
                .fakeMutLoan rfl hto' rfl, hwf', hml',
                hk'.mono (by omega), ⟨hallτ'.1, hvalid'⟩,
                fun Alpha hnone hdead =>
                  hclean' Alpha hnone hdead⟩
          | shrLoanRight hsource htarget hinner =>
              subst hsource
              subst htarget
              obtain ⟨ℓ, hfresh⟩ := exists_freshLoanOutside Λ
              obtain ⟨v', hsubV, hto', hwf', hml', hk',
                  hvalid', hclean'⟩ :=
                ih.1 hΓ hclosed hlive (Finset.Subset.trans hΛ
                    (Finset.subset_insert ℓ Λ)) hto hwf hml hk hvalid hallτ'.2
                  hinner (by omega)
              exact ⟨.shrLoan ℓ _ v',
                .shrLoanRight rfl rfl hfresh
                  (fun hmem => hfresh (hΛ hmem)) hsubV,
                .shrLoan rfl hto' rfl, hwf', hml',
                hk'.mono (by omega), ⟨hallτ'.1, hvalid'⟩,
                fun Alpha hnone hdead =>
                  hclean' Alpha hnone hdead⟩
          | mutBorrow hsource htarget hα hpromise hcurrent =>
              subst hsource
              subst htarget
              rename_i α β τ_p τ'_p τ_c τ'_c ds_p ds_c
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
                  obtain ⟨v', hsubV, hto', hwf', hml', hk',
                      hvalid', hclean'⟩ :=
                    ih.1 (Λ := insert ℓ Λ) hΓ hclosed hlive
                      (Finset.Subset.trans hΛInner
                        (Finset.subset_insert ℓ Λ))
                      htoInner hwf.2.2.1 hml hk hvalid.2.2.2 hallτ'.2.2
                      hcurrent (by omega)
                  obtain ⟨τ_compat, htoCompat, hcompat⟩ := hwf.2.1
                  have hcompatEq : τ_compat = τ_c :=
                    htoCompat.toBC_eq.symm.trans htoInner.toBC_eq
                  subst τ_compat
                  have hcompat' : BC.Compat D τ'_c τ'_p :=
                    BC.Compat.trans
                      (BC.Compat.symm (hcurrent.toSubtype.toCompat hD hwfC))
                      (BC.Compat.trans hcompat
                        (BC.Compat.symm
                          (hpromise.toSubtype.toCompat hD hwfP')))
                  exact ⟨.mutBorrow ℓ α₀ β τ'_p v',
                    .mutBorrow rfl rfl hα hpromise.toSubtype hsubV,
                    .mutBorrow rfl hto' rfl,
                    ⟨BC.LftLe.trans hα hwf.1,
                      ⟨τ'_c, hto', hcompat'⟩, hwf', hwfP'⟩, hml',
                    hk'.mono (by omega),
                    ⟨hvalid.1, hallτ'.1, hallτ'.2.1, hvalid'⟩,
                    fun Alpha hnone hdead =>
                      by
                        change α₀ ∉ Alpha ∧
                          v_c.NoHardPending Alpha at hnone
                        exact ⟨hnone.1,
                          hclean' Alpha hnone.2 hdead⟩⟩
              | deadMutBorrow hv htype =>
                  injection htype
                  subst_vars
                  rename_i α τ_p τ_c v_inner
                  cases v_inner with
                  | none =>
                      exact ⟨.deadMutBorrow β τ'_p τ'_c none,
                        .deadMutBorrow rfl rfl hα hpromise.toSubtype
                          hcurrent.toSubtype,
                        .deadMutBorrow rfl rfl,
                        ⟨BC.Compat.trans
                            (hpromise.toSubtype.toCompat hD hwfP')
                            (BC.Compat.trans hwf.1
                              (hcurrent.toSubtype.toCompat hD hwfC)),
                          BC.LftDead.leDead hwf.2.1 hα,
                          hwfP', hwfC'⟩, trivial,
                        trivial,
                        ⟨hallτ'.1, hallτ'.2.1, hallτ'.2.2⟩,
                        fun _ _ _ => trivial⟩
                  | some v_inner =>
                      have hbc : BC.Subtype D Δ.toBC Γ
                          (.mutBorrow α τ_p τ_c)
                          (.mutBorrow β τ'_p τ'_c) :=
                        .mutBorrow rfl rfl hα hpromise.toSubtype
                          hcurrent.toSubtype
                      obtain ⟨τ_compat, htoCompat, hcompat⟩ :=
                        hwf.2.2.1
                      have hcompatTarget : CompatType D v_inner
                          (.mutBorrow β τ'_p τ'_c) := by
                        refine ⟨τ_compat, htoCompat, ?_⟩
                        exact BC.Compat.trans hcompat (hbc.toCompat hD hwfτ)
                      exact ⟨.deadMutBorrow β τ'_p τ'_c (some v_inner),
                        .deadMutBorrow rfl rfl hα hpromise.toSubtype
                          hcurrent.toSubtype,
                        .deadMutBorrow rfl rfl,
                        ⟨BC.Compat.trans
                            (hpromise.toSubtype.toCompat hD hwfP')
                            (BC.Compat.trans hwf.1
                              (hcurrent.toSubtype.toCompat hD hwfC)),
                          BC.LftDead.leDead hwf.2.1 hα,
                          hcompatTarget,
                          hwf.2.2.2.1, hwf.2.2.2.2.1,
                          hwfP', hwfC'⟩, hml,
                        hk.mono (by omega),
                        ⟨hallτ'.1, hallτ'.2.1, hallτ'.2.2, hvalid.2.2.2⟩,
                        fun _ hnone _ => hnone⟩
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
                    trivial,
                    ⟨hvalid.1, hvalid.2.1, hallτ'.1, hallτ'.2⟩,
                    fun _ hnone _ => hnone⟩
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
                        trivial, ⟨hallτ'.1, hallτ'.2⟩,
                        fun _ _ _ => trivial⟩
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
                        hk.mono (by omega),
                        ⟨hallτ'.1, hallτ'.2, hvalid.2.2⟩,
                        fun _ hnone _ => hnone⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | mutLoan hsource htarget hα hinner =>
              subst hsource
              subst htarget
              rename_i α β τ_inner τ'_inner ds_inner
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
                        subtypeSequence.append_one hwf.2.1 hinner.toSubtype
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
                        hΓ.2 current β hml hα, trivial,
                        ⟨hvalid.1, hallτ'.1, hvalid.2.2.1, by
                          intro t ht
                          rcases List.mem_append.mp ht with ht | ht
                          · exact hvalid.2.2.2 t ht
                          · simp only [List.mem_singleton] at ht
                            subst t
                            exact hallτ'.2⟩,
                        fun Alpha hnone hdead =>
                          ⟨hnone.1, fun hβ => hΓ.not_live_of_dead
                            (hdead β hβ)
                            (hΓ.2 current β hml hα)⟩⟩
              | virtualMutLoan hv htype =>
                  injection htype
                  subst_vars
                  rename_i α₀ current v_inner τ_f τs
                  obtain ⟨k₀, m₀, m, hk₀, hbaseH, hseqH, hbudget⟩ := hk
                  cases β with
                  | none =>
                      change v_inner.loanSet ⊆ Λ at hΛ
                      obtain ⟨τ_v, htoInner, hbase⟩ := hwf.2.2.1
                      have hcurrentDead :
                          BC.LftDead Γ (some current) :=
                        .mem (fun hlv =>
                          hΓ.not_le_none hlv hα)
                      have hfixedDead :
                          BC.LftDead Γ (some α₀) :=
                        .leDead hcurrentDead hwf.2.1
                      have hfullSeq :
                          subtypeSeqH D Δ Γ (m₀ + m + 1) τ_v (τ_f :: τs) :=
                        .cons (hbaseH hfixedDead τ_v htoInner) hseqH
                          (by omega)
                      obtain ⟨v_f, hseqV, hto_f, hwf_f, hml_f,
                          hk_f, hvalid_f, hclean_f⟩ :=
                        ih.2 hΓ hclosed hlive Finset.Subset.rfl hΛ htoInner
                          hwf.1 hml hk₀ hvalid.2.2.1
                          (by
                            intro t ht
                            rcases List.mem_cons.mp ht with rfl | ht
                            · exact hvalid.2.2.2.1
                            · exact hvalid.2.2.2.2 t ht)
                          hfullSeq (by omega)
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
                          hk', hvalid', hclean'⟩ :=
                        ih.1 hΓ hclosed hlive hΛFinal hto_f hwf_f hml_f hk_f
                          hvalid_f hallτ'.2 hinner (by omega)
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
                        hk'.mono (by omega), ⟨trivial, hvalid'⟩,
                        fun Alpha hnone hdead =>
                          hclean' Alpha
                            (hclean_f Alpha hnone.2.2 hdead) hdead⟩
                  | some β =>
                      by_cases hβlive : BC.LftLive Γ β
                      · obtain ⟨τ_v, htoInner, hbase⟩ := hwf.2.2.1
                        have hseq :=
                          subtypeSequence.append_one hwf.2.2.2.1
                            hinner.toSubtype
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
                          ⟨k₀, m₀, m + ds_inner + 1, hk₀, hbaseH,
                            hseqH.append_one hinner, by omega⟩,
                          ⟨hvalid.1, hallτ'.1, hvalid.2.2.1,
                            hvalid.2.2.2.1, by
                              intro t ht
                              rcases List.mem_append.mp ht with ht | ht
                              · exact hvalid.2.2.2.2 t ht
                              · simp only [List.mem_singleton] at ht
                                subst t
                                exact hallτ'.2⟩,
                          fun Alpha hnone hdead =>
                            ⟨hnone.1,
                              fun hβ => hΓ.not_live_of_dead
                                (hdead β hβ) hβlive,
                              hnone.2.2⟩⟩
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
                        have hfullSeq :
                            subtypeSeqH D Δ Γ (m₀ + m + 1) τ_v (τ_f :: τs) :=
                          .cons (hbaseH hfixedDead τ_v htoInner) hseqH
                            (by omega)
                        obtain ⟨v_f, hseqV, hto_f, hwf_f, hml_f,
                            hk_f, hvalid_f, hclean_f⟩ :=
                          ih.2 hΓ hclosed hlive Finset.Subset.rfl hΛ htoInner
                            hwf.1 hml hk₀ hvalid.2.2.1
                            (by
                              intro t ht
                              rcases List.mem_cons.mp ht with rfl | ht
                              · exact hvalid.2.2.2.1
                              · exact hvalid.2.2.2.2 t ht)
                            hfullSeq (by omega)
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
                            hk', hvalid', hclean'⟩ :=
                          ih.1 hΓ hclosed hlive hΛFinal hto_f hwf_f hml_f hk_f
                            hvalid_f hallτ'.2 hinner (by omega)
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
                          hk'.mono (by omega),
                          ⟨hallτ'.1, hvalid'⟩,
                          fun Alpha hnone hdead =>
                            hclean' Alpha
                              (hclean_f Alpha hnone.2.2 hdead) hdead⟩
              | fakeMutLoan hv htoInner htype =>
                  injection htype
                  subst_vars
                  rename_i source v_inner τ_inner
                  change v_inner.loanSet ⊆ Λ at hΛ
                  change v_inner.WellFormed D Δ Γ at hwf
                  change v_inner.MutLoansLive Γ at hml
                  obtain ⟨v', hsubV, hto', hwf', hml', hk',
                      hvalid', hclean'⟩ :=
                    ih.1 hΓ hclosed hlive hΛ htoInner hwf hml hk hvalid.2
                      hallτ'.2 hinner (by omega)
                  exact ⟨.fakeMutLoan β v',
                    .fakeMutLoan rfl rfl hα hsubV,
                    .fakeMutLoan rfl hto' rfl, hwf', hml',
                    hk'.mono (by omega), ⟨hallτ'.1, hvalid'⟩,
                    fun Alpha hnone hdead =>
                      hclean' Alpha hnone hdead⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | shrLoan hsource htarget hα hinner =>
              subst hsource
              subst htarget
              rename_i α β τ_inner τ'_inner ds_inner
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
                  obtain ⟨v', hsubV, hto', hwf', hml', hk',
                      hvalid', hclean'⟩ :=
                    ih.1 (Λ := insert ℓ Λ) hΓ hclosed hlive
                      (Finset.Subset.trans hΛInner
                        (Finset.subset_insert ℓ Λ))
                      htoInner hwf hml hk hvalid.2 hallτ'.2 hinner (by omega)
                  exact ⟨.shrLoan ℓ β v',
                    .shrLoan rfl rfl hα hsubV,
                    .shrLoan rfl hto' rfl, hwf', hml',
                    hk'.mono (by omega), ⟨hallτ'.1, hvalid'⟩,
                    fun Alpha hnone hdead =>
                      hclean' Alpha hnone hdead⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | box hsource htarget hinner =>
              subst hsource
              subst htarget
              rename_i τb τb' ds_inner
              cases hto with
              | box hv htoInner htype =>
                  injection htype
                  subst_vars
                  rename_i v_inner τ_inner
                  change v_inner.loanSet ⊆ Λ at hΛ
                  change v_inner.WellFormed D Δ Γ at hwf
                  change v_inner.MutLoansLive Γ at hml
                  obtain ⟨v', hsubV, hto', hwf', hml', hk',
                      hvalid', hclean'⟩ :=
                    ih.1 hΓ hclosed hlive hΛ htoInner hwf hml
                      hk hvalid (show BC.Value.AllLive Γ' τb' from hallτ')
                      hinner (by omega)
                  exact ⟨.box v', .box rfl rfl hsubV,
                    .box rfl hto' rfl, hwf', hml',
                    hk'.mono (by omega), hvalid',
                    fun Alpha hnone hdead =>
                      hclean' Alpha hnone hdead⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | tuple hsource htarget hlen hlenn hcomponents =>
              subst hsource
              subst htarget
              rename_i _ _ ns
              cases hto with
              | tuple hv htype hlenTo htos =>
                  injection htype
                  subst_vars
                  rename_i τs' vs τs
                  classical
                  change Values.WellFormed D Δ Γ vs at hwf
                  change Values.MutLoansLive Γ vs at hml
                  change Values.SizedLe D Δ Γ vs k at hk
                  change Values.AllValidLifetimes Γ' vs at hvalid
                  change BC.Values.AllLive Γ' τs' at hallτ'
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
                        Values.SizedLe D Δ Γ outs (k + (1 + ns.sum)) ∧
                        Values.AllValidLifetimes Γ' outs ∧
                        (∀ (Alpha : Finset Lifetime),
                          Values.NoHardPending Alpha vs →
                          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                          Values.NoHardPending Alpha outs) := by
                    intro i hi
                    induction i with
                    | zero =>
                        exact ⟨[], rfl, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), trivial, trivial,
                          trivial, trivial,
                          (fun _ _ _ => trivial)⟩
                    | succ i ihi =>
                        have hiElem : i < vs.length := by omega
                        have hiTarget : i < τs'.length := by omega
                        obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                            hwfOut, hmlOut, hkOut, hvalidOut,
                            hcleanOut⟩ := ihi (by omega)
                        have hΛi :
                            vs[i].loanSet ⊆
                              Λ ∪ (Value.tuple outs).loanSet := by
                          intro ℓ hℓ
                          exact Finset.mem_union_left _
                            (hΛ (loanSet_get_subset_tuple vs i hiElem hℓ))
                        have hnsLe : ns[i]'(by omega) ≤ ns.sum :=
                          BC.Values.Nat.getElem_le_sum ns i (by omega)
                        obtain ⟨out, hsubOut, htoOut, hwfOne, hmlOne,
                            hkOne, hvalidOne, hcleanOne⟩ :=
                          ih.1 hΓ hclosed hlive hΛi (htos i hiElem)
                            (Values.WellFormed.get hwf i hiElem)
                            (Values.MutLoansLive.get hml i hiElem)
                            (Values.SizedLe.get hk i hiElem)
                            (Values.AllValidLifetimes.get hvalid i hiElem)
                            (BC.Values.AllLive.get hallτ' i hiTarget)
                            (hcomponents i (by omega)) (by omega)
                        refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
                          Values.WellFormed.append_one hwfOut hwfOne,
                          Values.MutLoansLive.append_one hmlOut hmlOne,
                          Values.SizedLe.append_one hkOut
                            (hkOne.mono (by omega)),
                          Values.AllValidLifetimes.append_one hvalidOut
                            hvalidOne,
                          ?_⟩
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
                        · intro Alpha hnone hdead
                          exact Values.NoHardPending.append_one
                            (hcleanOut Alpha hnone hdead)
                            (hcleanOne Alpha
                              (Values.NoHardPending.get
                                hnone i hiElem)
                              hdead)
                  obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                      hwfOut, hmlOut, hkOut, hvalidOut,
                      hcleanOut⟩ := build vs.length (by omega)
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
                    hwfOut, hmlOut, hkOut, hvalidOut,
                    fun Alpha hnone hdead =>
                      hcleanOut Alpha hnone hdead⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | mutLoanDeadLeft hsource htarget hdead hinner =>
              subst hsource
              subst htarget
              rename_i α τ_inner ds_inner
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
                  obtain ⟨k₀, m₀, m, hk₀, hbaseH, hseqH, hbudget⟩ := hk
                  obtain ⟨τ_v, htoInner, hbase⟩ := hwf.2.2.1
                  have hfixedDead :
                      BC.LftDead Γ (some α₀) :=
                    .leDead hdead hwf.2.1
                  have hfullSeq :
                      subtypeSeqH D Δ Γ (m₀ + m + 1) τ_v (τ_f :: τs) :=
                    .cons (hbaseH hfixedDead τ_v htoInner) hseqH (by omega)
                  obtain ⟨v_f, hseqV, hto_f, hwf_f, hml_f,
                      hk_f, hvalid_f, hclean_f⟩ :=
                    ih.2 hΓ hclosed hlive Finset.Subset.rfl hΛ htoInner hwf.1
                      hml hk₀ hvalid.2.2.1
                      (by
                        intro t ht
                        rcases List.mem_cons.mp ht with rfl | ht
                        · exact hvalid.2.2.2.1
                        · exact hvalid.2.2.2.2 t ht)
                      hfullSeq (by omega)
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
                      hk', hvalid', hclean'⟩ :=
                    ih.1 hΓ hclosed hlive hΛFinal hto_f hwf_f hml_f hk_f
                      hvalid_f hallτ' hinner (by omega)
                  have hsubResult :
                      Subtype D Δ Γ Λ
                        (.virtualMutLoan α₀ current v_inner τ_f τs)
                        v' :=
                    Subtype.trans hsubExpose hsubFinal
                      (Finset.union_subset Finset.subset_union_left
                        (Finset.Subset.trans hΛ
                          Finset.subset_union_left))
                  exact ⟨v', hsubResult, hto', hwf', hml',
                    hk'.mono (by omega), hvalid',
                    fun Alpha hnone hdead =>
                      hclean' Alpha
                        (hclean_f Alpha hnone.2.2 hdead) hdead⟩
              | fakeMutLoan hv htoInner htype =>
                  injection htype
                  subst_vars
                  rename_i source v_inner τ_inner
                  change v_inner.loanSet ⊆ Λ at hΛ
                  change v_inner.WellFormed D Δ Γ at hwf
                  change v_inner.MutLoansLive Γ at hml
                  obtain ⟨v', hsubV, hto', hwf', hml', hk',
                      hvalid', hclean'⟩ :=
                    ih.1 hΓ hclosed hlive hΛ htoInner hwf hml hk hvalid.2
                      hallτ' hinner (by omega)
                  exact ⟨v', .fakeMutLoanDeadLeft rfl hdead hsubV,
                    hto', hwf', hml', hk'.mono (by omega), hvalid',
                    fun Alpha hnone hdead =>
                      hclean' Alpha hnone hdead⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | shrLoanDeadLeft hsource htarget hdead hinner =>
              subst hsource
              subst htarget
              rename_i α τ_inner ds_inner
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
                  obtain ⟨v', hsubV, hto', hwf', hml', hk',
                      hvalid', hclean'⟩ :=
                    ih.1 (Λ := insert ℓ Λ) hΓ hclosed hlive
                      (Finset.Subset.trans hΛInner
                        (Finset.subset_insert ℓ Λ))
                      htoInner hwf hml hk hvalid.2 hallτ' hinner (by omega)
                  exact ⟨v', .shrLoanDeadLeft rfl hdead hsubV,
                    hto', hwf', hml', hk'.mono (by omega), hvalid',
                    fun Alpha hnone hdead =>
                      hclean' Alpha hnone hdead⟩
              | _ => simp_all [BC.Literal.Val.toType]
          | adt hsource htarget hlenα hlft hlenτ hlenn hargs =>
              rename_i T βs βs' τs' τs'' ns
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
                    .adt rfl rfl hlenα hlft hlenτ
                      (fun j hj => (hargs j hj).toSubtypeV)
                  obtain ⟨⟨hmem, hlenβ, hlenτs, hview,
                      nn, hnn, hnnlt, hmatch⟩, hwfvs⟩ := hwf
                  have hokf : BC.SubstWfOk D (D.lookup T) Δ.toBC τs' τs'' :=
                    ⟨hD, hlenτs.symm, hlenτs.symm.trans hlenτ,
                      (BC.Value.WellFormed.adt_iff.mp hwfτ).2,
                      (BC.Value.WellFormed.adt_iff.mp hwfτ').2,
                      List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
                        simp only [List.length_map] at h₀ h₁
                        simp only [List.getElem_map]
                        exact (hargs i h₀).toSubtypeV.toShape)⟩
                  have hfsub : ∀ (m : Nat) k
                      (hk : k < ((D.lookup T).fieldTypes m βs τs').length),
                      BC.Subtype D Δ.toBC Γ
                        ((D.lookup T).fieldTypes m βs τs')[k]
                        (((D.lookup T).fieldTypes m βs' τs'')[k]'(by
                          simpa only [BC.TypeDecl.fieldTypes,
                            List.length_map] using hk)) :=
                    fun m => BC.TypeDecl.fieldTypes_subtype (hD.consistent T)
                      (hD.wfVarianceCond T) (hD.wellFormedCtors T) hokf
                      hlenα hlft hlenτ (fun j hj => (hargs j hj).toSubtypeV)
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
                    exact ⟨μ, hμ, BC.Subtype.trans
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
                      BC.Subtype.trans hview hbcsub,
                      nn, hnn, hnnlt, fun τf hτf => ?_⟩,
                    hwfvs.1, hwfvs.2.1, hwfτ'⟩
                    subst hτf
                    obtain ⟨hlenvf, _, _⟩ := hmatch _ rfl
                    refine ⟨by rw [hlenvf, hlenf nn], ?_, ?_⟩
                    · intro k hk hk'
                      exact hcompatType nn hnn k hk hk'
                    · intro _ k hk hk'
                      exact hhasType nn hnn hnnlt k hk hk'
                  · exact Values.SizedLe.mono (vs := vs) hk (by omega)
                  · simp only [Value.AllValidLifetimes] at hvalid ⊢
                    simp only [BC.Value.AllLive] at hallτ'
                    refine ⟨hvalid.1, hvalid.2.1, hallτ'.1, ?_,
                      hvalid.2.2.2.2⟩
                    intro τ hτ
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
                    exact BC.Values.AllLive.get hallτ'.2 j hj
                  · intro Alpha hnone _
                    simpa only [Value.NoHardPending] using hnone
              | _ => simp_all [BC.Literal.Val.toType]
          | consAdt hsource htarget hargs hnidx hfieldTypes hlenυ hlenn
              hfields =>
              rename_i T n βs βs' τs' τs'' μs τf mHdr ns
              subst hsource
              subst htarget
              subst hfieldTypes
              clear ih hsize
              cases hto with
              | @cons _ _ _ _ αs τs _ _ vs _ hv hlenv htos hτ =>
                  injection hτ with hT hn hβ hτs hμ
                  subst hT; subst hn; subst hβ; subst hτs; subst hμ
                  subst hv
                  have hargsS := hargs.toSubtype
                  obtain ⟨_, hlenα, hlenτ⟩ := hargsS.adt_arity
                  obtain ⟨⟨hmem, hlenβ, hlenτs, hview,
                      nn, hnn, hnnlt, hmatch⟩, hwfvs⟩ := hwf
                  obtain rfl : n = nn := Option.some.inj hnn
                  have hhasType : ∀ k (hk : k < vs.length)
                      (hk' : k < ((D.lookup T).fieldTypes n βs' τs'').length),
                      HasType D Δ Γ vs[k]
                        ((D.lookup T).fieldTypes n βs' τs'')[k] :=
                    fun k hk hk' =>
                      ⟨_, htos k hk, (hfields k (by omega)).toSubtype⟩
                  refine ⟨.adt T (some n) false αs τs βs' τs'' vs,
                    .adt rfl rfl hargsS rfl (fun k _ => .refl rfl)
                      (fun m _ hm _ τf hτf k hk hk' => by
                        injection hm with hm
                        subst hm
                        subst hτf
                        exact hhasType k (by simpa using hk) hk')
                      (by simp),
                    .adt rfl rfl, ?_, hml, ?_, ?_, ?_⟩
                  · refine ⟨⟨hmem, by omega, by omega,
                      BC.Subtype.trans hview hargsS,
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
                  · exact Values.SizedLe.mono (vs := vs) hk (by omega)
                  · simp only [Value.AllValidLifetimes] at hvalid ⊢
                    simp only [BC.Value.AllLive] at hallτ'
                    refine ⟨hvalid.1, hvalid.2.1, hallτ'.1, ?_,
                      hvalid.2.2.2.2⟩
                    intro τ hτ
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
                    exact BC.Values.AllLive.get hallτ'.2 j hj
                  · intro Alpha hnone _
                    simpa only [Value.NoHardPending] using hnone
              | _ => simp_all [BC.Literal.Val.toType]
          | cons hsource htarget hargs hlenυ hlenn hfields =>
              rename_i T n βs βs' τs' τs'' μs μs' mHdr ns
              subst hsource
              subst htarget
              cases hto with
              | @cons _ _ _ _ αs τs _ _ vs _ hv hlenTo htos hτ =>
                  injection hτ with hT hn hβ hτs hμ
                  subst hT; subst hn; subst hβ; subst hτs; subst hμ
                  subst hv
                  classical
                  have hargsS := hargs.toSubtype
                  obtain ⟨_, hlenα, hlenτ⟩ := hargsS.adt_arity
                  obtain ⟨⟨hmem, hlenβ, hlenτs, hview,
                      nn, hnn, hnnlt, hmatch⟩, hwfvs⟩ := hwf
                  obtain rfl : n = nn := Option.some.inj hnn
                  have hshapeArgs :
                      τs'.map BC.Value.shape = τs''.map BC.Value.shape := by
                    have h := (hargsS.toCompat hD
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
                  have hkvs : Values.SizedLe D Δ Γ vs k := hk
                  have hvalidvs : Values.AllValidLifetimes Γ' vs :=
                    hvalid.2.2.2.2
                  have hallμs' : BC.Values.AllLive Γ' μs' := hallτ'.2.2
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
                        Values.SizedLe D Δ Γ outs
                          (k + mHdr + ns.sum) ∧
                        Values.AllValidLifetimes Γ' outs ∧
                        (∀ (Alpha : Finset Lifetime),
                          Values.NoHardPending Alpha vs →
                          (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
                          Values.NoHardPending Alpha outs) := by
                    intro i hi
                    induction i with
                    | zero =>
                        exact ⟨[], rfl, (fun _ hj _ => by omega),
                          (fun _ hj _ => by omega), trivial, trivial,
                          trivial, trivial,
                          (fun _ _ _ => trivial)⟩
                    | succ i ihi =>
                        have hiElem : i < vs.length := by omega
                        have hiTarget : i < μs'.length := by omega
                        obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                            hwfOut, hmlOut, hkOut, hvalidOut,
                            hcleanOut⟩ := ihi (by omega)
                        have hΛi :
                            vs[i].loanSet ⊆
                              Λ ∪ (Value.tuple outs).loanSet := by
                          intro ℓ hℓ
                          exact Finset.mem_union_left _
                            (hΛ (loanSet_get_subset_tuple vs i hiElem hℓ))
                        have hnsLe : ns[i]'(by omega) ≤ ns.sum :=
                          BC.Values.Nat.getElem_le_sum ns i (by omega)
                        obtain ⟨out, hsubOut, htoOut, hwfOne, hmlOne,
                            hkOne, hvalidOne, hcleanOne⟩ :=
                          ih.1 hΓ hclosed hlive hΛi (htos i hiElem)
                            (Values.WellFormed.get hwfvs.1 i hiElem)
                            (Values.MutLoansLive.get hmlvs i hiElem)
                            (Values.SizedLe.get hkvs i hiElem)
                            (Values.AllValidLifetimes.get hvalidvs i hiElem)
                            (BC.Values.AllLive.get hallμs' i hiTarget)
                            (hfields i (by omega)) (by omega)
                        refine ⟨outs ++ [out], by simp [hlenOut], ?_, ?_,
                          Values.WellFormed.append_one hwfOut hwfOne,
                          Values.MutLoansLive.append_one hmlOut hmlOne,
                          Values.SizedLe.append_one hkOut
                            (hkOne.mono (by omega)),
                          Values.AllValidLifetimes.append_one hvalidOut
                            hvalidOne,
                          ?_⟩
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
                        · intro Alpha hnone hdead
                          exact Values.NoHardPending.append_one
                            (hcleanOut Alpha hnone hdead)
                            (hcleanOne Alpha
                              (Values.NoHardPending.get hnone i hiElem)
                              hdead)
                  obtain ⟨outs, hlenOut, hsubsOut, htosOut,
                      hwfOut, hmlOut, hkOut, hvalidOut,
                      hcleanOut⟩ := build vs.length (by omega)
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
                    .adt rfl rfl hargsS (by omega) (fun k hk => hsubs k hk)
                      (by simp) (by simp),
                    .cons rfl (by omega)
                      (fun k hk => htosOut k (by omega) (by omega)) rfl,
                    ?_, hmlOut, ?_, ?_, ?_⟩
                  · refine ⟨⟨hmem, by omega, by omega,
                      BC.Subtype.trans hview hargsS,
                      _, rfl, hnnlt, ?_⟩,
                    hwfOut, hwfvs.2.1,
                    (BC.Value.WellFormed.cons_iff.mp hwfτ').1⟩
                    intro τf hτf
                    subst hτf
                    obtain ⟨hlenvf, _, _⟩ := hmatch _ rfl
                    exact ⟨by rw [hlenOut, hlenvf, hlenf n], hcompatOut,
                      by simp⟩
                  · exact Values.SizedLe.mono (vs := outs) hkOut (by omega)
                  · simp only [Value.AllValidLifetimes] at hvalid ⊢
                    simp only [BC.Value.AllLive] at hallτ'
                    refine ⟨hvalid.1, hvalid.2.1, hallτ'.1, ?_, ?_⟩
                    · intro τ hτ
                      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
                      exact BC.Values.AllLive.get hallτ'.2.1 j hj
                    · exact hvalidOut
                  · intro Alpha hnone hdead
                    exact hcleanOut Alpha hnone hdead
              | _ => simp_all [BC.Literal.Val.toType]
        · intro Γ Γ' Λ₀ Λ v τ τs k s hΓ hclosed hlive hΛ₀ hΛ hto hwf hml hk
            hvalid hallτs hseq hsize
          cases τs with
          | nil =>
              exact ⟨v, rfl, hto, hwf, hml, hk.mono (by omega), hvalid,
                fun _ hnone _ => hnone⟩
          | cons τ' τs =>
              cases hseq with
              | cons hhd htl hsum =>
                  obtain ⟨v₁, hsub₁, hto₁, hwf₁, hml₁, hk₁,
                      hvalid₁, hclean₁⟩ :=
                    ih.1 hΓ hclosed hlive hΛ hto hwf hml hk hvalid
                      (hallτs τ' (by simp)) hhd (by omega)
                  have hsub₁Base : Subtype D Δ Γ Λ₀ v v₁ :=
                    hsub₁.antiLoanSet hΛ₀
                  have hΛ₀Next :
                      Λ₀ ∪ v.loanSet ⊆ Λ ∪ v₁.loanSet :=
                    Finset.union_subset
                      (Finset.Subset.trans hΛ₀ Finset.subset_union_left)
                      (Finset.Subset.trans hΛ Finset.subset_union_left)
                  have hΛNext : v₁.loanSet ⊆ Λ ∪ v₁.loanSet :=
                    Finset.subset_union_right
                  obtain ⟨v_f, hrest, hto_f, hwf_f, hml_f, hk_f,
                      hvalid_f, hclean_f⟩ :=
                    ih.2 hΓ hclosed hlive hΛ₀Next hΛNext hto₁ hwf₁ hml₁ hk₁
                      hvalid₁ (fun t ht => hallτs t (by simp [ht])) htl
                      (by omega)
                  exact ⟨v_f, ⟨v₁, hsub₁Base, hto₁, hrest⟩,
                    hto_f, hwf_f, hml_f, hk_f.mono (by omega), hvalid_f,
                    fun Alpha hnone hdead =>
                      hclean_f Alpha
                        (hclean₁ Alpha hnone hdead) hdead⟩
  constructor
  · obtain ⟨ds, hsubH⟩ := hsub.exists_sized
    obtain ⟨v', hsub', hto', hwf', hml', hk', hvalid',
      hclean'⟩ :=
    (key (k + ds + 1)).1
      (Λ := Λ) hΓ hclosed hlive hΛ hto hwf hml hk hvalid hallτ' hsubH
      (by omega)
    exact ⟨v', hsub', hto', hwf', hml', hvalid', hclean'⟩
  · intro Λ₀ τs hΛ₀ hallτs hseq
    obtain ⟨s, hseqH⟩ := hseq.exists_sized
    obtain ⟨v', hseq', hto', hwf', hml', hk', hvalid',
        hclean'⟩ :=
      (key (k + s + 1)).2
        hΓ hclosed hlive hΛ₀ hΛ hto hwf hml hk hvalid hallτs hseqH (by omega)
    exact ⟨v', hseq', hto', hwf', hml', hvalid', hclean'⟩
/-- Transport a single BC subtyping step back to LLBCα.

    `Γ'` is the context the *result*'s lifetimes must be valid in; `Subtype-Trans`
    forces it to be fixed before the witness is built, since the witness replaces
    the rule's intermediate type by its `Γ'`-nullified image
    (`BC.Value.killOutside`).  The two side conditions are the ones
    `BC.SubtypeH.killRel` needs; the intended instance is
    `Γ = Γ₀.killSet Alpha`, `Γ' = Γ₀`. -/
theorem transportSubtypeBackward {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Λ : Finset LoanId} {v : Value} {τ τ' : BC.Value}
    (hD : D.WellFormed)
    (hΓ : LftCtxWellFormed Γ)
    (hclosed : BC.LftCtx.UpClosed Γ Γ')
    (hlive : ∀ x : Lifetime, BC.LftLive Γ x → BC.LftLive Γ' x)
    (hΛ : v.loanSet ⊆ Λ)
    (hml : v.MutLoansLive Γ)
    (hwf : v.WellFormed D Δ Γ)
    (hvalid : v.AllValidLifetimes Γ')
    (hto : ToBC v τ)
    (hallτ' : BC.Value.AllLive Γ' τ')
    (hsub : BC.Subtype D Δ.toBC Γ τ τ') :
    ∃ v', Subtype D Δ Γ Λ v v' ∧ ToBC v' τ' ∧
      v'.AllValidLifetimes Γ' := by
  obtain ⟨k, hk⟩ := hwf.exists_sizedLe
  obtain ⟨v', hsub', hto', hwf', hml', hvalid', hclean'⟩ :=
    (transportSubtypeBackwardCore hD hΓ hclosed hlive hΛ hml hwf hk hvalid
      hto hallτ' hsub).1
  exact ⟨v', hsub', hto', hvalid'⟩

theorem transportSubtypeSequenceBackward {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Λ₀ Λ : Finset LoanId}
    {v : Value} {τ : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hΓ : LftCtxWellFormed Γ)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hml : v.MutLoansLive Γ)
    (hwf : v.WellFormed D Δ Γ)
    (hto : ToBC v τ)
    (hclosed : BC.LftCtx.UpClosed Γ Γ')
    (hlive : ∀ x : Lifetime, BC.LftLive Γ x → BC.LftLive Γ' x)
    (hvalid : v.AllValidLifetimes Γ')
    (hallτs : ∀ σ ∈ τs, BC.Value.AllLive Γ' σ)
    (hseq : subtypeSequence D Δ Γ τ τs) :
    ∃ v', subtypedValSequence D Δ Γ Λ₀ v τs v' ∧
      ToBC v' (latestFuture τ τs) ∧
      v'.WellFormed D Δ Γ ∧ v'.MutLoansLive Γ ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        v.NoHardPending Alpha →
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.NoHardPending Alpha) := by
  obtain ⟨k, hk⟩ := hwf.exists_sizedLe
  exact (transportSubtypeBackwardCore hD hΓ hclosed hlive hΛ hml hwf hk hvalid
    hto (toBC_allLive hvalid hto) (BC.Subtype.refl' τ)).2 hΛ₀ hallτs hseq
end BorrowCheck.LLBCA
