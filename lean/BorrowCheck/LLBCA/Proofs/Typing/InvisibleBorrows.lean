module

public import BorrowCheck.LLBCA.Proofs.Typing.StrictViewBorrows

@[expose] public section

/-!
  **Invisible positions under LLBCα subtyping** (`reports/bc3-r10w1-frames.md`, Round 13).

  A mutable borrow at a position BC does not see in the target of an LLBCα subtyping is either a
  borrow at a position BC does not see in the source, with the same loan, lifetimes, promises
  and content BC view (its *signature*), or a borrow of the same signature inside a content that
  the step hid together with a hiding evidence (`HidingEvidence`): the content of a virtual
  mutable loan, of a bottom, of a reserved loan made inactive (all forgettable), of an
  activated reserved borrow or loan (typed against the BC view they stand for), or a field of a
  folded value (typed against its declared field type). The kill-step typing of a mutable
  borrow only depends on its signature (`HasType` is BC subtyping of `toBC`), so the first case
  transports the source's `frozen_kill_steps` and the second one derives it from the evidence.
  The statement holds for every LLBCα subtyping, hence for the outputs of
  `transportSubtypeBackwardCoreH`, `Value.strictify` and `BC.Subtype.retargetValue`.
-/

namespace BorrowCheck.LLBCA

/-- The signature of a mutable borrow: its loan, initial and current lifetimes, promises, and
    the BC view of its content. -/
structure MutBorrowSig where
  ℓ : LoanId
  α₀ : Lifetime
  α : Option Lifetime
  τ_p_0 : BC.Ty
  τ_p : BC.Ty
  τ_c : BC.Ty

/-- `v` has, at some position, a mutable borrow of signature `s`. -/
def Value.HasMutBorrowSig (v : Value) (s : MutBorrowSig) : Prop :=
  ∃ P w, Read v P (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w) ∧ w.toBC = s.τ_c

/-- `v` has, at a position BC does not see, a mutable borrow of signature `s`. -/
def Value.InvisMutBorrowSig (v : Value) (s : MutBorrowSig) : Prop :=
  ∃ P w, Read v P (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w) ∧ ¬ v.VisibleAlong P ∧
    w.toBC = s.τ_c

/-- The evidence a subtyping step leaves on a content it hides (`Subtype-VirtualMutableLoan`,
    `-Right`, `Subtype-Bot`, `-Bot-Bot-Value`, `Subtype-ReservedLoan` making it inactive:
    forgettable; `Subtype-ActivatedReserved{Borrow,Loan}` and their `-Right` forms: typed
    against the BC view the node stands for; `Subtype-Adt` with a folded target: the field typed
    against its declared field type in `Γ.kill ζ`). -/
inductive HidingEvidence (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (c : Value) : Prop where
  | forgettable {Α : BC.LftSet} {inside : Bool} :
      Forgettable D Δ Γ Α inside c → HidingEvidence D Δ Γ c
  | activatedBorrow {Α : BC.LftSet} {β : Option Lifetime} {τ_f τ_p : BC.Ty} :
      BC.Subtype D Δ.toBC Γ Α c.toBC (.mutBorrow β τ_f τ_p) → HidingEvidence D Δ Γ c
  | activatedLoan {Α : BC.LftSet} {β : Option Lifetime} {τ_f : BC.Ty} :
      BC.Subtype D Δ.toBC Γ Α c.toBC (.mutLoan β τ_f) → HidingEvidence D Δ Γ c
  | foldedField {Α : BC.LftSet} {ζ : Option Lifetime} {T : String} {T_d : BC.TypeDecl}
      {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty} {ηs : List Lifetime}
      {τf : List BC.Ty} {k : Nat} :
      D.HasTypeDecl T T_d →
      T_d.fieldTypesExists n αs τs (ηs.map some) = τf →
      (∀ hk : k < τf.length, BC.Subtype D Δ.toBC (Γ.killOpt ζ) Α c.toBC τf[k]) →
      HidingEvidence D Δ Γ c

/-- **The dichotomy.** Every mutable borrow at a position BC does not see in `v'` is, with the
    same signature, either at a position BC does not see in `v`, or inside a content carrying a
    hiding evidence. -/
def Value.InvisibleKept (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (v v' : Value) : Prop :=
  ∀ s, v'.InvisMutBorrowSig s →
    v.InvisMutBorrowSig s ∨ ∃ c, HidingEvidence D Δ Γ c ∧ c.HasMutBorrowSig s

namespace InvisibleBorrows

theorem has_of_invis {v : Value} {s : MutBorrowSig} (h : v.InvisMutBorrowSig s) :
    v.HasMutBorrowSig s :=
  let ⟨P, w, hr, _, hw⟩ := h
  ⟨P, w, hr, hw⟩

/-- A borrow at a position BC does not see in a child is at such a position in the parent. -/
theorem invis_of_child {v c : Value} {e : PathElem} {s : MutBorrowSig}
    (hc : v.childAt e = some c) (h : c.InvisMutBorrowSig s) : v.InvisMutBorrowSig s := by
  obtain ⟨P, w, hr, hn, hw⟩ := h
  refine ⟨e :: P, w, Read.cons_iff.mpr ⟨c, hc, hr⟩, fun hv => ?_, hw⟩
  obtain ⟨d, hd, hdv⟩ := Value.visibleAlong_cons.mp hv
  obtain rfl : d = c := Option.some.inj ((Value.childAt_of_visibleChildAt hd).symm.trans hc)
  exact hn hdv

/-- Every borrow of a child BC does not see is at a position BC does not see in the parent. -/
theorem invis_of_hidden_child {v c : Value} {e : PathElem} {s : MutBorrowSig}
    (hc : v.childAt e = some c) (hn : v.visibleChildAt e = none) (h : c.HasMutBorrowSig s) :
    v.InvisMutBorrowSig s := by
  obtain ⟨P, w, hr, hw⟩ := h
  refine ⟨e :: P, w, Read.cons_iff.mpr ⟨c, hc, hr⟩, fun hv => ?_, hw⟩
  obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
  rw [hn] at hd
  cases hd

/-- A borrow at a position BC does not see is below a child: one BC sees, at a position BC does
    not see in it, or one BC does not see. -/
theorem invis_cases {v : Value} {s : MutBorrowSig} (h : v.InvisMutBorrowSig s) :
    ∃ e c, v.childAt e = some c ∧
      ((v.visibleChildAt e = some c ∧ c.InvisMutBorrowSig s) ∨
        (v.visibleChildAt e = none ∧ c.HasMutBorrowSig s)) := by
  obtain ⟨P, w, hr, hn, hw⟩ := h
  cases P with
  | nil => exact absurd (Value.visibleAlong_nil v) hn
  | cons e P =>
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      refine ⟨e, c, hc, ?_⟩
      cases hvc : v.visibleChildAt e with
      | none => exact .inr ⟨rfl, P, w, hr', hw⟩
      | some d =>
          obtain rfl : d = c :=
            Option.some.inj ((Value.childAt_of_visibleChildAt hvc).symm.trans hc)
          refine .inl ⟨rfl, P, w, hr', fun hv => hn ?_, hw⟩
          exact Value.visibleAlong_cons.mpr ⟨d, hvc, hv⟩

theorem kept_refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (v : Value) :
    v.InvisibleKept D Δ Γ v :=
  fun _ h => .inl h

theorem kept_trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v₀ v₁ v₂ : Value}
    (h₁ : v₀.InvisibleKept D Δ Γ v₁) (h₂ : v₁.InvisibleKept D Δ Γ v₂) :
    v₀.InvisibleKept D Δ Γ v₂ := by
  intro s hs
  rcases h₂ s hs with h | h
  · exact h₁ s h
  · exact .inr h

/-- A target without children has no borrow at a position BC does not see. -/
theorem kept_leaf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v v' : Value}
    (h : ∀ e, v'.childAt e = none) : v.InvisibleKept D Δ Γ v' := by
  intro s hs
  obtain ⟨e, c, hc, -⟩ := invis_cases hs
  rw [h e] at hc
  cases hc

/-- A target built from a child `c` of the source (an unwrapping). -/
theorem kept_of_child {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v c v' : Value}
    {e : PathElem} (hc : v.childAt e = some c) (h : c.InvisibleKept D Δ Γ v') :
    v.InvisibleKept D Δ Γ v' := by
  intro s hs
  rcases h s hs with h | h
  · exact .inl (invis_of_child hc h)
  · exact .inr h

/-- A target with a single child `c'`, at the edge `E`, which BC sees. -/
theorem kept_visible_child {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v v' c' : Value}
    {E : PathElem} (hch : ∀ e d, v'.childAt e = some d → e = E ∧ d = c')
    (hvis : v'.visibleChildAt E = some c')
    (h : ∀ s, c'.InvisMutBorrowSig s →
      v.InvisMutBorrowSig s ∨ ∃ c, HidingEvidence D Δ Γ c ∧ c.HasMutBorrowSig s) :
    v.InvisibleKept D Δ Γ v' := by
  intro s hs
  obtain ⟨e, d, hd, hcase⟩ := invis_cases hs
  obtain ⟨rfl, rfl⟩ := hch e d hd
  rcases hcase with ⟨-, hi⟩ | ⟨hn, -⟩
  · exact h s hi
  · rw [hvis] at hn
    cases hn

/-- A target with a single child `c'`, at the edge `E`, which BC does not see. -/
theorem kept_hidden_child {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v v' c' : Value}
    {E : PathElem} (hch : ∀ e d, v'.childAt e = some d → e = E ∧ d = c')
    (hvis : v'.visibleChildAt E = none)
    (h : ∀ s, c'.HasMutBorrowSig s →
      v.InvisMutBorrowSig s ∨ ∃ c, HidingEvidence D Δ Γ c ∧ c.HasMutBorrowSig s) :
    v.InvisibleKept D Δ Γ v' := by
  intro s hs
  obtain ⟨e, d, hd, hcase⟩ := invis_cases hs
  obtain ⟨rfl, rfl⟩ := hch e d hd
  rcases hcase with ⟨hv, -⟩ | ⟨-, hh⟩
  · rw [hvis] at hv
    cases hv
  · exact h s hh

/-- A hidden content carrying a hiding evidence. -/
theorem of_evidence {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v c : Value}
    (he : HidingEvidence D Δ Γ c) :
    ∀ s, c.HasMutBorrowSig s →
      v.InvisMutBorrowSig s ∨ ∃ c, HidingEvidence D Δ Γ c ∧ c.HasMutBorrowSig s :=
  fun _ h => .inr ⟨c, he, h⟩

end InvisibleBorrows

/-- `HidingEvidence.foldedField` from the field typed against its declared type in σ-form. -/
theorem HidingEvidence.foldedField_subst {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {c : Value} {Α : BC.LftSet} {ζ : Option Lifetime} {T : String} {T_d : BC.TypeDecl}
    {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty} {ηs : List Lifetime} {k : Nat}
    (hd : D.HasTypeDecl T T_d)
    (h : ∀ hk : k < (T_d.ctor n).fields.length, BC.Subtype D Δ.toBC (Γ.killOpt ζ) Α c.toBC
      (BC.Ty.subst (T_d.substParamsExists n αs τs (ηs.map some)) (T_d.ctor n).fields[k].type)) :
    HidingEvidence D Δ Γ c := by
  refine .foldedField (Α := Α) (ζ := ζ) (n := n) (αs := αs) (τs := τs) (ηs := ηs) (k := k) hd rfl
    fun hk => ?_
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa only [BC.TypeDecl.length_fieldTypesExists, BC.Constructor.types,
      List.length_map] using hk
  simpa only [BC.TypeDecl.fieldTypesExists, BC.Constructor.types, List.getElem_map] using h hk'


open InvisibleBorrows in
/-- **Invisible positions under LLBCα subtyping.** -/
theorem Subtype.invisibleKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype D Δ Γ Α Λ v v') : v.InvisibleKept D Δ Γ v' := by
  induction h with
  | refl he =>
      subst he
      exact kept_refl _
  | transRule _ _ ih₁ ih₂ => exact kept_trans ih₁ ih₂
  | literalValue hv hv' =>
      subst hv hv'
      exact InvisibleBorrows.kept_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | mutBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      exact kept_visible_child (E := .deref) (fun e d h => by
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) rfl
        fun s hs => (ih s hs).imp_left (invis_of_child (e := .deref) rfl)
  | deadMutBorrow hv hv' =>
      subst hv hv'
      cases ‹Option Value› with
      | none =>
          exact InvisibleBorrows.kept_leaf fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      | some w =>
          exact kept_hidden_child (E := .bot) (fun e d h => by
              cases e with
              | bot =>
                  simp only [Value.childAt, Option.some.injEq] at h
                  exact ⟨rfl, h.symm⟩
              | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h) rfl
            fun s hs => .inl (invis_of_hidden_child (e := .bot) rfl rfl hs)
  | cyclicMutBorrow hv hv' =>
      subst hv hv'
      exact kept_hidden_child (E := .cycle) (fun e d h => by
          cases e with
          | cycle =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h) rfl
        fun s hs => .inl (invis_of_hidden_child (e := .cycle) rfl rfl hs)
  | pinnedMutBorrow hv hv' =>
      subst hv hv'
      exact kept_hidden_child (E := .deref) (fun e d h => by
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) rfl
        fun s hs => .inl (invis_of_hidden_child (e := .deref) rfl rfl hs)
  | shrBorrow hv hv' =>
      subst hv hv'
      exact InvisibleBorrows.kept_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | deadShrBorrow hv hv' =>
      subst hv hv'
      cases ‹Option Value› with
      | none =>
          exact InvisibleBorrows.kept_leaf fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      | some w =>
          exact kept_hidden_child (E := .bot) (fun e d h => by
              cases e with
              | bot =>
                  simp only [Value.childAt, Option.some.injEq] at h
                  exact ⟨rfl, h.symm⟩
              | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h) rfl
            fun s hs => .inl (invis_of_hidden_child (e := .bot) rfl rfl hs)
  | mutLoan hv hv' =>
      subst hv hv'
      exact InvisibleBorrows.kept_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | cyclicMutLoan hv hv' =>
      subst hv hv'
      exact InvisibleBorrows.kept_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | virtualMutLoan hv hv' _ _ _ _ _ hf =>
      subst hv hv'
      exact kept_hidden_child (E := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) rfl
        (of_evidence (.forgettable hf))
  | fakeMutLoan hv hv' _ _ ih =>
      subst hv hv'
      exact kept_visible_child (E := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) rfl
        fun s hs => (ih s hs).imp_left (invis_of_child (e := .loan) rfl)
  | @virtualMutLoanDeadLeft _ _ _ _ _ _ _ τ_f τ_s vl hv _ hlen h0 hlast _ _ ih =>
      subst hv
      have hchain : ∀ i (hi : i < vl.length), (vl[0]'(by omega)).InvisibleKept D Δ Γ vl[i] := by
        intro i
        induction i with
        | zero => intro _; exact kept_refl _
        | succ i ihi =>
            intro hi
            exact kept_trans (ihi (by omega)) (ih i (by simp only [List.length_cons] at hlen ⊢; omega))
      have hk := hchain ((τ_f :: τ_s).length) (by omega)
      rw [hlast] at hk
      simp only [h0] at hk
      exact kept_of_child (e := .loan) rfl hk
  | fakeMutLoanDeadLeft hv _ _ ih =>
      subst hv
      exact kept_of_child (e := .loan) rfl ih
  | shrLoan hv hv' _ _ _ ih =>
      subst hv hv'
      exact kept_visible_child (E := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) rfl
        fun s hs => (ih s hs).imp_left (invis_of_child (e := .loan) rfl)
  | resBorrow hv hv' =>
      subst hv hv'
      exact InvisibleBorrows.kept_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | cyclicResBorrow hv hv' =>
      subst hv hv'
      exact InvisibleBorrows.kept_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | activatedResBorrow hv hv' _ _ htyped =>
      subst hv hv'
      exact kept_hidden_child (E := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) rfl
        (of_evidence (.activatedBorrow htyped))
  | activatedResBorrowLeft hv _ _ _ ih =>
      subst hv
      exact kept_of_child (e := .loan) rfl ih
  | activatedResBorrowRight hv' htyped =>
      subst hv'
      exact kept_hidden_child (E := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) rfl
        (of_evidence (.activatedBorrow htyped))
  | @resLoan _ _ _ _ _ _ res res' vis vis' ℓ α₀ β₀ α α' β β' τ_p τ'_p τ_f τs τs' hv hv'
      _ _ _ _ _ _ _ hf _ _ ih =>
      subst hv hv'
      cases res' with
      | true =>
          exact kept_visible_child (E := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) rfl
            fun s hs => (ih s hs).imp_left (invis_of_child (e := .loan) rfl)
      | false =>
          exact kept_hidden_child (E := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) rfl
            (of_evidence (.forgettable (hf rfl)))
  | cyclicResLoan hv hv' =>
      subst hv hv'
      exact kept_hidden_child (E := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) rfl
        fun s hs => .inl (invis_of_hidden_child (e := .loan) rfl rfl hs)
  | activatedResLoan hv hv' _ _ _ htyped =>
      subst hv hv'
      exact kept_hidden_child (E := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) rfl
        (of_evidence (.activatedLoan htyped))
  | activatedResLoanLeft hv _ _ _ _ ih =>
      subst hv
      exact kept_of_child (e := .loan) rfl ih
  | activatedResLoanRight hv' _ _ _ htyped =>
      subst hv'
      exact kept_hidden_child (E := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) rfl
        (of_evidence (.activatedLoan htyped))
  | box hv hv' _ ih =>
      subst hv hv'
      exact kept_visible_child (E := .deref) (fun e d h => by
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) rfl
        fun s hs => (ih s hs).imp_left (invis_of_child (e := .deref) rfl)
  | fnPtr hv hv' =>
      subst hv hv'
      exact InvisibleBorrows.kept_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | bot hv hv' _ hf =>
      subst hv hv'
      exact kept_hidden_child (E := .bot) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h) rfl
        (of_evidence (.forgettable hf))
  | botBotEmpty hv hv' =>
      subst hv hv'
      exact InvisibleBorrows.kept_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | botBotValue hv hv' _ _ hf =>
      subst hv hv'
      exact kept_hidden_child (E := .bot) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h) rfl
        (of_evidence (.forgettable hf))
  | deadMutBorrowValue hv hv' _ _ _ _ hf =>
      subst hv hv'
      exact kept_hidden_child (E := .bot) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h) rfl
        (of_evidence (.forgettable hf))
  | deadShrBorrowValue hv hv' _ _ _ hf =>
      subst hv hv'
      exact kept_hidden_child (E := .bot) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h) rfl
        (of_evidence (.forgettable hf))
  | mutBorrowDeadRight hv' _ _ hf =>
      subst hv'
      exact kept_hidden_child (E := .bot) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h) rfl
        (of_evidence (.forgettable hf))
  | shrBorrowDeadRight hv' _ _ hf =>
      subst hv'
      exact kept_hidden_child (E := .bot) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h) rfl
        (of_evidence (.forgettable hf))
  | shrLoanDeadLeft hv _ _ ih =>
      subst hv
      exact kept_of_child (e := .loan) rfl ih
  | virtualMutLoanRight hv hv' _ _ hf =>
      subst hv hv'
      exact kept_hidden_child (E := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) rfl
        (of_evidence (.forgettable hf))
  | fakeMutLoanRight hv hv' _ ih =>
      subst hv hv'
      exact kept_visible_child (E := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) rfl ih
  | shrLoanRight hv hv' _ _ _ _ ih =>
      subst hv hv'
      exact kept_visible_child (E := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) rfl ih
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro s hs
      obtain ⟨e, d, hd, hcase⟩ := invis_cases hs
      cases e with
      | field i =>
          simp only [Value.childAt] at hd
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hd
          have hi : i < _ := hlen ▸ hlt
          rcases hcase with ⟨-, hinv⟩ | ⟨hn, -⟩
          · exact (ih i hi s hinv).imp_left
              (invis_of_child (e := .field i) (by simp only [Value.childAt, List.getElem?_eq_getElem hi]))
          · simp only [Value.visibleChildAt, List.getElem?_eq_getElem hlt] at hn
            cases hn
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd
  | @adt _ _ _ _ _ _ cons cons' _ _ _ _ _ _ _ _ _ _ _ hv hv' _ _ _ _ _ _ _ _ _ hlen _ hfold ih =>
      subst hv hv'
      intro s hs
      obtain ⟨e, d, hd, hcase⟩ := invis_cases hs
      cases e with
      | field i =>
          simp only [Value.childAt] at hd
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hd
          have hi : i < _ := hlen ▸ hlt
          rcases hcase with ⟨-, hinv⟩ | ⟨hn, hhas⟩
          · exact (ih i hi s hinv).imp_left
              (invis_of_child (e := .field i) (by simp only [Value.childAt, List.getElem?_eq_getElem hi]))
          · cases cons' with
            | true =>
                simp only [Value.visibleChildAt, List.getElem?_eq_getElem hlt] at hn
                cases hn
            | false =>
                obtain ⟨T_d, αs', -, -, -, hdecl, -, -, -, htyped⟩ := hfold rfl
                exact .inr ⟨_, HidingEvidence.foldedField_subst hdecl (htyped _ rfl i hlt), hhas⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd
  | symbolicElim hv hv' =>
      subst hv hv'
      exact InvisibleBorrows.kept_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | symbolicSubtype hv hv' =>
      subst hv hv'
      exact InvisibleBorrows.kept_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | ifThenElse hs ht _ _ ih =>
      subst hs ht
      exact kept_visible_child (E := .ifThenElse) (fun e d h => by
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at h) rfl
        fun s hs => (ih s hs).imp_left (invis_of_child (e := .ifThenElse) rfl)


/-! ### Constructor applications without hidden lifetimes -/

/-- Every constructor application (unfolded ADT value) of `v` has no hidden lifetime and no
    fold anchor, as local well-formedness requires. -/
def Value.UnfoldedClean (v : Value) : Prop :=
  ∀ (P : PathElems) (Tau : String) (n : Nat) (αs : Option AdtHeader)
    (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    Read v P (.adt Tau n true αs τs υs ηs ζ φ) → ηs = [] ∧ ζ = none

namespace UnfoldedClean

/-- The root of `v` is not a constructor application with hidden lifetimes or a fold anchor. -/
def Root (v : Value) : Prop :=
  ∀ (Tau : String) (n : Nat) (αs : Option AdtHeader) (τs : List BC.Ty)
    (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    v = .adt Tau n true αs τs υs ηs ζ φ → ηs = [] ∧ ζ = none

theorem child {v c : Value} {e : PathElem} (h : v.UnfoldedClean) (hc : v.childAt e = some c) :
    c.UnfoldedClean :=
  fun P _ _ _ _ _ _ _ _ hr => h (e :: P) _ _ _ _ _ _ _ _ (Read.cons_iff.mpr ⟨c, hc, hr⟩)

theorem read {v r : Value} {P : PathElems} (h : v.UnfoldedClean) (hr : Read v P r) :
    r.UnfoldedClean :=
  fun Q _ _ _ _ _ _ _ _ hq => h (P ++ Q) _ _ _ _ _ _ _ _ (hr.append hq)

theorem root {v : Value} (h : v.UnfoldedClean) : Root v :=
  fun _ _ _ _ _ _ _ _ hv => h [] _ _ _ _ _ _ _ _ (.base rfl hv.symm)

theorem of_children {v : Value} (hroot : Root v)
    (hch : ∀ e c, v.childAt e = some c → c.UnfoldedClean) : v.UnfoldedClean := by
  intro P Tau n αs τs υs ηs ζ φ hr
  cases P with
  | nil => exact hroot _ _ _ _ _ _ _ _ (Read.det hr (.base rfl rfl)).symm
  | cons e P =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact hch e c hc P _ _ _ _ _ _ _ _ hrc

theorem single {v c : Value} {E : PathElem} (hroot : Root v)
    (hch : ∀ e d, v.childAt e = some d → e = E ∧ d = c) (hc : c.UnfoldedClean) :
    v.UnfoldedClean :=
  of_children hroot fun e d hd => by
    obtain ⟨-, rfl⟩ := hch e d hd
    exact hc

theorem leaf {v : Value} (hroot : Root v) (h : ∀ e, v.childAt e = none) : v.UnfoldedClean :=
  of_children hroot fun e d hd => by
    rw [h e] at hd
    cases hd

/-- Local well-formedness gives it. -/
theorem of_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {ad : Bool} {v : Value} (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γ Α ad) :
    v.UnfoldedClean := by
  intro P Tau n αs τs υs ηs ζ φ hr
  obtain ⟨Α', hw⟩ := hwf.read hr hD
  obtain ⟨T_d, -, -, -, -, -, hcons, -⟩ := hw
  obtain ⟨h₁, h₂, -⟩ := hcons rfl
  exact ⟨h₁, h₂⟩

end UnfoldedClean

open UnfoldedClean in
/-- **LLBCα subtyping keeps the constructor applications without hidden lifetimes**
    (`Subtype-Adt` unfolds only values with `η⃗ = []`, and drops the anchor of an unfolded
    target). -/
theorem Subtype.unfoldedClean {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype D Δ Γ Α Λ v v') : v.UnfoldedClean → v'.UnfoldedClean := by
  induction h with
  | refl he =>
      subst he
      exact id
  | transRule _ _ ih₁ ih₂ => exact fun hc => ih₂ (ih₁ hc)
  | literalValue hv hv' =>
      subst hv hv'
      exact fun _ => leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | mutBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      exact fun hc => single (E := .deref) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (ih (child (e := .deref) hc rfl))
  | deadMutBorrow hv hv' =>
      subst hv hv'
      cases ‹Option Value› with
      | none =>
          exact fun _ => leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      | some w =>
          exact fun hc => single (E := .bot) (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun e d h => by
              cases e with
              | bot =>
                  simp only [Value.childAt, Option.some.injEq] at h
                  exact ⟨rfl, h.symm⟩
              | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
            (child (e := .bot) hc rfl)
  | cyclicMutBorrow hv hv' =>
      subst hv hv'
      exact fun hc => single (E := .cycle) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | cycle =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h)
        (child (e := .cycle) hc rfl)
  | pinnedMutBorrow hv hv' =>
      subst hv hv'
      exact fun hc => single (E := .deref) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (child (e := .deref) hc rfl)
  | shrBorrow hv hv' =>
      subst hv hv'
      exact fun _ => leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | deadShrBorrow hv hv' =>
      subst hv hv'
      cases ‹Option Value› with
      | none =>
          exact fun _ => leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      | some w =>
          exact fun hc => single (E := .bot) (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun e d h => by
              cases e with
              | bot =>
                  simp only [Value.childAt, Option.some.injEq] at h
                  exact ⟨rfl, h.symm⟩
              | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
            (child (e := .bot) hc rfl)
  | mutLoan hv hv' =>
      subst hv hv'
      exact fun _ => leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | cyclicMutLoan hv hv' =>
      subst hv hv'
      exact fun _ => leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | virtualMutLoan hv hv' _ _ _ _ _ _ ih =>
      subst hv hv'
      exact fun hc => single (E := .loan) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (ih (child (e := .loan) hc rfl))
  | fakeMutLoan hv hv' _ _ ih =>
      subst hv hv'
      exact fun hc => single (E := .loan) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (ih (child (e := .loan) hc rfl))
  | @virtualMutLoanDeadLeft _ _ _ _ _ _ _ τ_f τ_s vl hv _ hlen h0 hlast _ _ ih =>
      subst hv
      intro hc
      have hchain : ∀ i (hi : i < vl.length), vl[i].UnfoldedClean := by
        intro i
        induction i with
        | zero =>
            intro _
            simp only [h0]
            exact child (e := .loan) hc rfl
        | succ i ihi =>
            intro hi
            exact ih i (by simp only [List.length_cons] at hlen ⊢; omega) (ihi (by omega))
      have hk := hchain ((τ_f :: τ_s).length) (by omega)
      rwa [hlast] at hk
  | fakeMutLoanDeadLeft hv _ _ ih =>
      subst hv
      exact fun hc => ih (child (e := .loan) hc rfl)
  | shrLoan hv hv' _ _ _ ih =>
      subst hv hv'
      exact fun hc => single (E := .loan) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (ih (child (e := .loan) hc rfl))
  | resBorrow hv hv' =>
      subst hv hv'
      exact fun _ => leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | cyclicResBorrow hv hv' =>
      subst hv hv'
      exact fun _ => leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | activatedResBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      exact fun hc => single (E := .loan) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (ih (child (e := .loan) hc rfl))
  | activatedResBorrowLeft hv _ _ _ ih =>
      subst hv
      exact fun hc => ih (child (e := .loan) hc rfl)
  | activatedResBorrowRight hv' _ =>
      subst hv'
      exact fun hc => single (E := .loan) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) hc
  | resLoan hv hv' _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv hv'
      exact fun hc => single (E := .loan) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (ih (child (e := .loan) hc rfl))
  | cyclicResLoan hv hv' =>
      subst hv hv'
      exact fun hc => single (E := .loan) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (child (e := .loan) hc rfl)
  | activatedResLoan hv hv' _ _ _ _ ih =>
      subst hv hv'
      exact fun hc => single (E := .loan) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (ih (child (e := .loan) hc rfl))
  | activatedResLoanLeft hv _ _ _ _ ih =>
      subst hv
      exact fun hc => ih (child (e := .loan) hc rfl)
  | activatedResLoanRight hv' _ _ _ _ =>
      subst hv'
      exact fun hc => single (E := .loan) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) hc
  | box hv hv' _ ih =>
      subst hv hv'
      exact fun hc => single (E := .deref) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (ih (child (e := .deref) hc rfl))
  | fnPtr hv hv' =>
      subst hv hv'
      exact fun _ => leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | bot hv hv' _ _ _ ih =>
      subst hv hv'
      exact fun hc => single (E := .bot) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (ih hc)
  | botBotEmpty hv hv' =>
      subst hv hv'
      exact fun _ => leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | botBotValue hv hv' _ _ _ _ ih =>
      subst hv hv'
      exact fun hc => single (E := .bot) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (ih (child (e := .bot) hc rfl))
  | deadMutBorrowValue hv hv' _ _ _ _ _ _ ih | deadShrBorrowValue hv hv' _ _ _ _ _ ih =>
      subst hv hv'
      exact fun hc => single (E := .bot) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (ih (child (e := .bot) hc rfl))
  | mutBorrowDeadRight hv' _ _ _ _ _ ih | shrBorrowDeadRight hv' _ _ _ _ ih =>
      subst hv'
      exact fun hc => single (E := .bot) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (ih hc)
  | shrLoanDeadLeft hv _ _ ih =>
      subst hv
      exact fun hc => ih (child (e := .loan) hc rfl)
  | virtualMutLoanRight hv hv' _ _ _ _ _ ih =>
      subst hv hv'
      exact fun hc => single (E := .loan) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (ih hc)
  | fakeMutLoanRight hv hv' _ ih =>
      subst hv hv'
      exact fun hc => single (E := .loan) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (ih hc)
  | shrLoanRight hv hv' _ _ _ _ ih =>
      subst hv hv'
      exact fun hc => single (E := .loan) (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (ih hc)
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro hc
      refine of_children (fun _ _ _ _ _ _ _ _ h => by cases h) fun e d hd => ?_
      cases e with
      | field i =>
          simp only [Value.childAt] at hd
          obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hd
          have hi : i < _ := hlen ▸ hi'
          exact ih i hi (child (e := .field i) hc
            (by simp [Value.childAt, List.getElem?_eq_getElem hi]))
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd
  | adt hv hv' _ _ _ _ _ hη hφ hζ _ hlen _ _ ih =>
      subst hv hv'
      intro hc
      refine of_children (fun _ _ _ _ _ _ _ _ h => ?_) fun e d hd => ?_
      · cases h
        refine ⟨?_, hζ⟩
        by_contra hne
        exact absurd (hη hne).2 (by simp)
      · cases e with
        | field i =>
            simp only [Value.childAt] at hd
            obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hd
            have hi : i < _ := hlen ▸ hi'
            exact ih i hi (child (e := .field i) hc
              (by simp [Value.childAt, List.getElem?_eq_getElem hi]))
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd
  | symbolicElim hv hv' =>
      subst hv hv'
      exact fun _ => leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | symbolicSubtype hv hv' =>
      subst hv hv'
      exact fun _ => leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | ifThenElse hs ht _ _ ih =>
      subst hs ht
      exact fun hc => single (E := .ifThenElse) (fun _ _ _ _ _ _ _ _ h => by cases h)
        (fun e d h => by
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at h)
        (ih (child (e := .ifThenElse) hc rfl))

/-! ### Positions

The positional form of the dichotomy: a kept borrow is matched with a source position whose
folded ancestors are those that `frozen_kill_steps` reads (`Env.InsideFoldedHiding`,
`Env.InsideFoldedNotHiding`), at the value level. -/

/-- `v.InsideFoldedHidingAlong P α₀`: a strict prefix of `P` reads, in `v`, a folded ADT value
    whose hidden lifetimes contain `α₀`: the value-level form of `Env.InsideFoldedHiding`. -/
def Value.InsideFoldedHidingAlong (v : Value) (P : PathElems) (α₀ : Lifetime) : Prop :=
  ∃ (Q : PathElems) (e : PathElem) (S : PathElems) (Tau : String) (n : Nat)
    (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    P = Q ++ e :: S ∧ Read v Q (.adt Tau n false αs τs υs ηs ζ φ) ∧ α₀ ∈ ηs

/-- A mutable borrow of signature `s`, at a position of `v` BC does not see, standing for the
    position `P'` of `v'`: its folded ancestors hiding `α₀` remain folded ancestors hiding `α₀`
    at `P'`, and, when `nh`, the live-form clause of `frozen_kill_steps` at `P'` is one at the
    source position. -/
def Value.KeptBorrowAt (v v' : Value) (P' : PathElems) (s : MutBorrowSig) (nh : Bool) : Prop :=
  ∃ P w, Read v P (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w) ∧ ¬ v.VisibleAlong P ∧
    w.toBC = s.τ_c ∧
    (∀ a, v.InsideFoldedHidingAlong P a → v'.InsideFoldedHidingAlong P' a) ∧
    (nh = true → v'.InsideFoldedNotHidingAlong P' s.α₀ → v.InsideFoldedNotHidingAlong P s.α₀)

/-- A mutable borrow of signature `s` at a position BC sees in a content carrying a hiding
    evidence; when `nh`, the position `P'` of `v'` is not subject to the live-form clause. -/
def Value.EvidenceBorrowAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (v' : Value)
    (P' : PathElems) (s : MutBorrowSig) (nh : Bool) : Prop :=
  ∃ c R w, HidingEvidence D Δ Γ c ∧ c.UnfoldedClean ∧ c.VisibleAlong R ∧
    Read c R (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w) ∧ w.toBC = s.τ_c ∧
    (nh = true → ¬ v'.InsideFoldedNotHidingAlong P' s.α₀)

/-- A mutable borrow of signature `s` at a position BC sees inside a forgettable content
    (`Subtype-VirtualMutableLoan`, `-Right`, `Subtype-Bot`, `-Bot-Bot-Value`, a reserved loan
    made inactive), whose position `P'` of `v'` asks for the live form only if it is dead. -/
def Value.ForgetEvidenceAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (v' : Value)
    (P' : PathElems) (s : MutBorrowSig) : Prop :=
  ∃ (c : Value) (R : PathElems) (w : Value) (Α : BC.LftSet) (inside : Bool),
    Forgettable D Δ Γ Α inside c ∧ c.UnfoldedClean ∧ c.VisibleAlong R ∧
    Read c R (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w) ∧ w.toBC = s.τ_c ∧
    (s.α = none ∨ ¬ v'.InsideFoldedNotHidingAlong P' s.α₀)

/-- **The positional dichotomy.** Every mutable borrow at a position `P'` BC does not see in
    `v'` is kept from a position of `v` (`Value.KeptBorrowAt`) or lies at a visible position of
    a content carrying a hiding evidence (`Value.EvidenceBorrowAt`). -/
def Value.InvisibleKeptAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (v v' : Value) :
    Prop :=
  ∀ (P' : PathElems) (s : MutBorrowSig) (w' : Value),
    Read v' P' (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w') → w'.toBC = s.τ_c →
    ¬ v'.VisibleAlong P' →
    ∃ nh, v.KeptBorrowAt v' P' s nh ∨ v'.EvidenceBorrowAt D Δ Γ P' s nh

/-- Forgettability reaches the children BC sees, in the same lifetime context when the value
    is not a constructor application with hidden lifetimes. -/
theorem Forgettable.visibleChild_ofClean {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v c : Value} {e : PathElem}
    (hf : Forgettable D Δ Γ Α inside v) (hc : v.visibleChildAt e = some c)
    (hroot : UnfoldedClean.Root v) :
    ∃ Α' inside', Forgettable D Δ Γ Α' inside' c := by
  cases v with
  | tuple vs =>
      cases e with
      | field k =>
          simp only [Value.visibleChildAt] at hc
          obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          cases hf with
          | tuple hv hall =>
              cases hv
              exact ⟨_, _, hall k hk⟩
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at hc
  | box d =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | box hv hi =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at hc
  | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | mutBorrow hv hsub hi =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at hc
  | fakeMutLoan α d =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | fakeMutLoan hv hallow hi =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at hc
  | shrLoan vis ℓ α d =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | shrLoan hv hallow hi =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at hc
  | resLoan res ℓ α₀ α τ_p d vis β₀ β τ_f τs =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              cases hf with
              | resLoan hv hsub hi hbc =>
                  cases hv
                  exact ⟨_, _, hi⟩
              | _ => simp_all
          | _ => simp [Value.visibleChildAt] at hc
      | false => simp [Value.visibleChildAt] at hc
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field k =>
              simp only [Value.visibleChildAt] at hc
              obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hc
              obtain ⟨rfl, rfl⟩ := hroot _ _ _ _ _ _ _ _ rfl
              cases hf with
              | adt hv hd hc' hlenτ hn hlenvs hclause hΓh hfields =>
                  cases hv
                  subst hΓh
                  have h := hfields k hk
                  simp only [Option.toList_none, List.flatMap_nil,
                    BC.LftCtx.extend_nil_of_live (Γ := Γ) (X := []) (by simp)] at h
                  exact ⟨_, _, h⟩
              | _ => simp_all
          | _ => simp [Value.visibleChildAt] at hc
      | false => simp [Value.visibleChildAt] at hc
  | ifThenElse sym b d τ_i_0 τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | ifThenElse hv hi hbc =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at hc
  | _ => simp [Value.visibleChildAt] at hc

/-- **Kill-steps of the borrows BC sees in a forgettable content**: Forgettable-MutableBorrow
    types the content of each at its promise once its current lifetime is killed. -/
theorem Forgettable.visibleAlong_mutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} :
    ∀ {R : PathElems} {c : Value} {Α : BC.LftSet} {inside : Bool},
    Forgettable D Δ Γ Α inside c → c.UnfoldedClean → c.VisibleAlong R →
    Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    BC.Subtype D Δ.toBC (Γ.killOpt α) ∅ w.toBC τ_p
  | [], c, Α, inside, hf, _, _, hr => by
      have hv := Read.det hr (.base rfl rfl)
      subst hv
      cases hf with
      | mutBorrow hv hsub hi =>
          cases hv
          exact hsub
      | _ => simp_all
  | e :: R, c, Α, inside, hf, hcl, hv, hr => by
      obtain ⟨d, hd, hdv⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨d', hd', hrd⟩ := Read.cons_iff.mp hr
      rw [Value.childAt_of_visibleChildAt hd] at hd'
      cases hd'
      obtain ⟨Α', inside', hfd⟩ := hf.visibleChild_ofClean hd (UnfoldedClean.root hcl)
      exact Forgettable.visibleAlong_mutBorrow hfd
        (UnfoldedClean.child hcl (Value.childAt_of_visibleChildAt hd)) hdv hrd

namespace InvisibleBorrowsAt

/-- `v` is a folded ADT value hiding `α₀`. -/
def FoldedHiding (v : Value) (α₀ : Lifetime) : Prop :=
  ∃ (Tau : String) (n : Nat) (αs : Option AdtHeader) (τs : List BC.Ty)
    (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    v = .adt Tau n false αs τs υs ηs ζ φ ∧ α₀ ∈ ηs

/-- `v` is not a folded ADT value. -/
def NotFolded (v : Value) : Prop :=
  ∀ (Tau : String) (n : Nat) (αs : Option AdtHeader) (τs : List BC.Ty)
    (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    v ≠ .adt Tau n false αs τs υs ηs ζ φ

theorem not_foldedHiding {v : Value} (h : NotFolded v) {α₀ : Lifetime} :
    ¬ FoldedHiding v α₀ := by
  rintro ⟨Tau, n, αs, τs, υs, ηs, ζ, φ, hv, -⟩
  exact h Tau n αs τs υs ηs ζ φ hv

theorem hiding_cons {v c : Value} {e : PathElem} {P : PathElems} {α₀ : Lifetime}
    (hc : v.childAt e = some c) :
    v.InsideFoldedHidingAlong (e :: P) α₀ ↔
      FoldedHiding v α₀ ∨ c.InsideFoldedHidingAlong P α₀ := by
  constructor
  · rintro ⟨Q, e', S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
    cases Q with
    | nil =>
        exact .inl ⟨Tau, n, αs, τs, υs, ηs, ζ, φ, (Read.det hr (.base rfl rfl)).symm, hη⟩
    | cons q Q =>
        simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
        rw [hc] at hd
        cases hd
        exact .inr ⟨Q, e', S, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hrd, hη⟩
  · rintro (⟨Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩ | ⟨Q, e', S, Tau, n, αs, τs, υs, ηs, ζ, φ,
      rfl, hr, hη⟩)
    · exact ⟨[], e, P, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, .base rfl rfl, hη⟩
    · exact ⟨e :: Q, e', S, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl,
        Read.cons_iff.mpr ⟨c, hc, hr⟩, hη⟩

theorem notHiding_cons {v c : Value} {e : PathElem} {P : PathElems} {α₀ : Lifetime}
    (hc : v.childAt e = some c) :
    v.InsideFoldedNotHidingAlong (e :: P) α₀ ↔
      (∃ (k : Nat) (Tau : String) (n : Nat) (αs : Option AdtHeader)
          (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
          (φ : Bool), e = .field k ∧ v = .adt Tau n false αs τs υs ηs ζ φ ∧ α₀ ∉ ηs ∧
          c.VisibleAlong P) ∨
      (v.upToFoldedChildAt e = some c ∧ c.InsideFoldedNotHidingAlong P α₀) := by
  constructor
  · rintro ⟨Q, k, S, Tau, n, αs, τs, υs, ηs, ζ, φ, υ, hP, hvQ, hrQ, hη, hυ, hvυ⟩
    cases Q with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        have hv := (Read.det hrQ (.base rfl rfl)).symm
        subst hv
        simp only [Value.childAt] at hc
        rw [hc] at hυ
        cases hυ
        exact .inl ⟨k, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, rfl, hη, hvυ⟩
    | cons q Q =>
        simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        obtain ⟨d, hd, hdQ⟩ := Value.visibleAlongUpToFolded_cons.mp hvQ
        have hd' := Value.childAt_of_upToFoldedChildAt hd
        rw [hc] at hd'
        cases hd'
        obtain ⟨d', hd'', hrd⟩ := Read.cons_iff.mp hrQ
        rw [hc] at hd''
        cases hd''
        exact .inr ⟨hd, Q, k, S, Tau, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, hdQ, hrd, hη, hυ, hvυ⟩
  · rintro (⟨k, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, rfl, hη, hvis⟩ |
      ⟨hup, Q, k, S, Tau, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, hvQ, hrQ, hη, hυ, hvυ⟩)
    · exact ⟨[], k, P, Tau, n, αs, τs, υs, ηs, ζ, φ, c, rfl,
        Value.visibleAlongUpToFolded_nil _, .base rfl rfl, hη, hc, hvis⟩
    · exact ⟨e :: Q, k, S, Tau, n, αs, τs, υs, ηs, ζ, φ, υ, rfl,
        Value.visibleAlongUpToFolded_cons.mpr ⟨c, hup, hvQ⟩, Read.cons_iff.mpr ⟨c, hc, hrQ⟩,
        hη, hυ, hvυ⟩

theorem notHiding_of_notFolded {v c : Value} {e : PathElem} {P : PathElems} {α₀ : Lifetime}
    (hc : v.childAt e = some c) (hnf : NotFolded v)
    (h : v.InsideFoldedNotHidingAlong (e :: P) α₀) :
    v.upToFoldedChildAt e = some c ∧ c.InsideFoldedNotHidingAlong P α₀ := by
  rcases (notHiding_cons hc).mp h with ⟨k, Tau, n, αs, τs, υs, ηs, ζ, φ, -, hv, -⟩ | h
  · exact absurd hv (hnf Tau n αs τs υs ηs ζ φ)
  · exact h

theorem invis_cons {v c : Value} {e : PathElem} {P : PathElems} (hc : v.childAt e = some c)
    (h : ¬ c.VisibleAlong P) : ¬ v.VisibleAlong (e :: P) := by
  intro hv
  obtain ⟨d, hd, hdv⟩ := Value.visibleAlong_cons.mp hv
  rw [Value.childAt_of_visibleChildAt hd] at hc
  cases hc
  exact h hdv

theorem invis_hidden {v : Value} {e : PathElem} {P : PathElems}
    (hn : v.visibleChildAt e = none) : ¬ v.VisibleAlong (e :: P) := by
  intro hv
  obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
  rw [hn] at hd
  cases hd

theorem invis_child {v c : Value} {e : PathElem} {P : PathElems}
    (hvis : v.visibleChildAt e = some c) (h : ¬ v.VisibleAlong (e :: P)) :
    ¬ c.VisibleAlong P :=
  fun hcv => h (Value.visibleAlong_cons.mpr ⟨c, hvis, hcv⟩)

theorem kept_refl {v : Value} {P : PathElems} {s : MutBorrowSig} {w : Value}
    (hr : Read v P (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w)) (hw : w.toBC = s.τ_c)
    (hn : ¬ v.VisibleAlong P) : v.KeptBorrowAt v P s true :=
  ⟨P, w, hr, hn, hw, fun _ h => h, fun _ h => h⟩

/-- A kept borrow below matching children. -/
theorem kept_lift {v v' c c' : Value} {E E' : PathElem} {R : PathElems} {s : MutBorrowSig}
    {nh nh' : Bool} (hc : v.childAt E = some c) (hc' : v'.childAt E' = some c')
    (hH : ∀ a, FoldedHiding v a → v'.InsideFoldedHidingAlong (E' :: R) a)
    (hNH : nh' = true → v'.InsideFoldedNotHidingAlong (E' :: R) s.α₀ →
      nh = true ∧ v.upToFoldedChildAt E = some c ∧ c'.InsideFoldedNotHidingAlong R s.α₀)
    (h : c.KeptBorrowAt c' R s nh) : v.KeptBorrowAt v' (E' :: R) s nh' := by
  obtain ⟨P, w, hr, hn, hw, hhid, hnh⟩ := h
  refine ⟨E :: P, w, Read.cons_iff.mpr ⟨c, hc, hr⟩, invis_cons hc hn, hw, fun a hH' => ?_,
    fun h₁ h₂ => ?_⟩
  · rcases (hiding_cons hc).mp hH' with hf | hf
    · exact hH a hf
    · exact (hiding_cons hc').mpr (.inr (hhid a hf))
  · obtain ⟨h₃, hup, h₄⟩ := hNH h₁ h₂
    exact (notHiding_cons hc).mpr (.inr ⟨hup, hnh h₃ h₄⟩)

/-- A kept borrow below a child of the source that the target replaces. -/
theorem kept_unwrap {v c v' : Value} {E : PathElem} {P' : PathElems} {s : MutBorrowSig}
    {nh nh' : Bool} (hc : v.childAt E = some c) (hnf : NotFolded v)
    (hNH : nh' = true → nh = true ∧ v.upToFoldedChildAt E = some c)
    (h : c.KeptBorrowAt v' P' s nh) : v.KeptBorrowAt v' P' s nh' := by
  obtain ⟨P, w, hr, hn, hw, hhid, hnh⟩ := h
  refine ⟨E :: P, w, Read.cons_iff.mpr ⟨c, hc, hr⟩, invis_cons hc hn, hw, fun a hH' => ?_,
    fun h₁ h₂ => ?_⟩
  · rcases (hiding_cons hc).mp hH' with hf | hf
    · exact absurd hf (not_foldedHiding hnf)
    · exact hhid a hf
  · obtain ⟨h₃, hup⟩ := hNH h₁
    exact (notHiding_cons hc).mpr (.inr ⟨hup, hnh h₃ h₂⟩)

/-- A kept borrow below a node the target wraps around a value the source steps to. -/
theorem kept_wrap {v v' c' : Value} {E' : PathElem} {R : PathElems} {s : MutBorrowSig}
    {nh : Bool} (hc' : v'.childAt E' = some c') (hnf' : NotFolded v')
    (h : v.KeptBorrowAt c' R s nh) : v.KeptBorrowAt v' (E' :: R) s nh := by
  obtain ⟨P, w, hr, hn, hw, hhid, hnh⟩ := h
  refine ⟨P, w, hr, hn, hw, fun a hH' => (hiding_cons hc').mpr (.inr (hhid a hH')),
    fun h₁ h₂ => hnh h₁ (notHiding_of_notFolded hc' hnf' h₂).2⟩

theorem evidence_lift {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v' c' : Value}
    {E' : PathElem} {R : PathElems} {s : MutBorrowSig} {nh nh' : Bool}
    (hNH : nh' = true → v'.InsideFoldedNotHidingAlong (E' :: R) s.α₀ →
      nh = true ∧ c'.InsideFoldedNotHidingAlong R s.α₀)
    (h : c'.EvidenceBorrowAt D Δ Γ R s nh) : v'.EvidenceBorrowAt D Δ Γ (E' :: R) s nh' := by
  obtain ⟨c, R₀, w, he, hcl, hv, hr, hw, hnh⟩ := h
  exact ⟨c, R₀, w, he, hcl, hv, hr, hw, fun h₁ h₂ => by
    obtain ⟨h₃, h₄⟩ := hNH h₁ h₂
    exact hnh h₃ h₄⟩

theorem evidence_mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v₁ v₂ : Value}
    {P₁ P₂ : PathElems} {s : MutBorrowSig} {nh₁ nh₂ : Bool}
    (hNH : nh₂ = true → v₂.InsideFoldedNotHidingAlong P₂ s.α₀ →
      nh₁ = true ∧ v₁.InsideFoldedNotHidingAlong P₁ s.α₀)
    (h : v₁.EvidenceBorrowAt D Δ Γ P₁ s nh₁) : v₂.EvidenceBorrowAt D Δ Γ P₂ s nh₂ := by
  obtain ⟨c, R₀, w, he, hcl, hv, hr, hw, hnh⟩ := h
  exact ⟨c, R₀, w, he, hcl, hv, hr, hw, fun h₁ h₂ => by
    obtain ⟨h₃, h₄⟩ := hNH h₁ h₂
    exact hnh h₃ h₄⟩

/-- The borrows below a single child: the target has no other child. -/
theorem dispatch {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v v' c' : Value}
    {E' : PathElem} (hch : ∀ e d, v'.childAt e = some d → e = E' ∧ d = c')
    (hin : ∀ R s w', Read c' R (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w') → w'.toBC = s.τ_c →
      ¬ v'.VisibleAlong (E' :: R) →
      ∃ nh, v.KeptBorrowAt v' (E' :: R) s nh ∨ v'.EvidenceBorrowAt D Δ Γ (E' :: R) s nh) :
    v.InvisibleKeptAt D Δ Γ v' := by
  intro P' s w' hr hw hn
  cases P' with
  | nil => exact absurd (Value.visibleAlong_nil v') hn
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := hch e d hd
      exact hin R s w' hrd hw hn

theorem dispatch_leaf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v v' : Value}
    (h : ∀ e, v'.childAt e = none) : v.InvisibleKeptAt D Δ Γ v' := by
  intro P' s w' hr _ hn
  cases P' with
  | nil => exact absurd (Value.visibleAlong_nil v') hn
  | cons e R =>
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hr
      rw [h e] at hd
      cases hd

/-- A hidden child carrying an evidence: its borrows at positions BC sees are evidence
    borrows, the others are given. -/
theorem hidden_in {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v v' c' : Value}
    {E' : PathElem} (hc' : v'.childAt E' = some c') (hnf' : NotFolded v')
    (hup' : v'.upToFoldedChildAt E' = none) (he : HidingEvidence D Δ Γ c')
    (hcl' : c'.UnfoldedClean)
    (hin : ∀ R s w', Read c' R (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w') → w'.toBC = s.τ_c →
      ¬ c'.VisibleAlong R →
      ∃ nh, v.KeptBorrowAt v' (E' :: R) s nh ∨ v'.EvidenceBorrowAt D Δ Γ (E' :: R) s nh) :
    ∀ R s w', Read c' R (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w') → w'.toBC = s.τ_c →
      ¬ v'.VisibleAlong (E' :: R) →
      ∃ nh, v.KeptBorrowAt v' (E' :: R) s nh ∨ v'.EvidenceBorrowAt D Δ Γ (E' :: R) s nh := by
  intro R s w' hr hw _
  by_cases hv : c'.VisibleAlong R
  · refine ⟨true, .inr ⟨c', R, w', he, hcl', hv, hr, hw, fun _ h => ?_⟩⟩
    have := (notHiding_of_notFolded hc' hnf' h).1
    rw [hup'] at this
    cases this
  · exact hin R s w' hr hw hv

theorem not_hiding_of_visible {c : Value} {P : PathElems} {α₀ : Lifetime}
    (hv : c.VisibleAlong P) : ¬ c.InsideFoldedHidingAlong P α₀ := by
  rintro ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hr, -⟩
  obtain ⟨-, hvr⟩ := (hr.visibleAlong_append (e :: S)).mp hv
  obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hvr
  simp [Value.visibleChildAt] at hd

/-- A hidden content the subtyping steps from a hidden content of the source (an activated
    reserved borrow's): a borrow BC sees in the target content with the signature of a borrow BC
    sees in the source content is kept (the step left it unchanged); the other borrows BC sees
    in the target content carry the evidence. -/
theorem hidden_in_kept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v v' c c' : Value}
    {E : PathElem} (hc : v.childAt E = some c) (hc' : v'.childAt E = some c')
    (hn : v.visibleChildAt E = none) (hnf : NotFolded v) (hnf' : NotFolded v')
    (hup' : v'.upToFoldedChildAt E = none) (he : HidingEvidence D Δ Γ c')
    (hcl' : c'.UnfoldedClean)
    (hin : ∀ R s w', Read c' R (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w') → w'.toBC = s.τ_c →
      ¬ c'.VisibleAlong R →
      ∃ nh, v.KeptBorrowAt v' (E :: R) s nh ∨ v'.EvidenceBorrowAt D Δ Γ (E :: R) s nh) :
    ∀ R s w', Read c' R (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w') → w'.toBC = s.τ_c →
      ¬ v'.VisibleAlong (E :: R) →
      ∃ nh, v.KeptBorrowAt v' (E :: R) s nh ∨ v'.EvidenceBorrowAt D Δ Γ (E :: R) s nh := by
  intro R s w' hr hw hn'
  have hNH : ¬ v'.InsideFoldedNotHidingAlong (E :: R) s.α₀ := fun h => by
    have := (notHiding_of_notFolded hc' hnf' h).1
    rw [hup'] at this
    cases this
  by_cases hsrc : ∃ P w, Read c P (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w) ∧ c.VisibleAlong P ∧
      w.toBC = s.τ_c
  · obtain ⟨P, w, hrP, hvP, hwP⟩ := hsrc
    refine ⟨true, .inl ⟨E :: P, w, Read.cons_iff.mpr ⟨c, hc, hrP⟩, invis_hidden hn, hwP,
      fun _ hH => ?_, fun _ h => absurd h hNH⟩⟩
    rcases (hiding_cons hc).mp hH with hf | hf
    · exact absurd hf (not_foldedHiding hnf)
    · exact absurd hf (not_hiding_of_visible hvP)
  · exact hidden_in hc' hnf' hup' he hcl' hin R s w' hr hw hn'

/-- The borrows below a hidden child: a kept or evidence borrow of a child the source steps to. -/
theorem hidden_lift {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v v' c c' : Value}
    {E E' : PathElem} (hc : v.childAt E = some c) (hc' : v'.childAt E' = some c')
    (hnf : NotFolded v) (hnf' : NotFolded v') (hup' : v'.upToFoldedChildAt E' = none)
    (ih : c.InvisibleKeptAt D Δ Γ c') :
    ∀ R s w', Read c' R (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w') → w'.toBC = s.τ_c →
      ¬ c'.VisibleAlong R →
      ∃ nh, v.KeptBorrowAt v' (E' :: R) s nh ∨ v'.EvidenceBorrowAt D Δ Γ (E' :: R) s nh := by
  intro R s w' hr hw hn
  have hNH : v'.InsideFoldedNotHidingAlong (E' :: R) s.α₀ → False := fun h => by
    have := (notHiding_of_notFolded hc' hnf' h).1
    rw [hup'] at this
    cases this
  obtain ⟨nh, h | h⟩ := ih R s w' hr hw hn
  · exact ⟨true, .inl (kept_lift hc hc' (fun _ hf => absurd hf (not_foldedHiding hnf))
      (fun _ h => absurd h hNH) h)⟩
  · exact ⟨true, .inr (evidence_lift (fun _ h => absurd h hNH) h)⟩

/-- The borrows below a visible child of the target, from a child of the source. -/
theorem visible_lift {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v v' c c' : Value}
    {E E' : PathElem} (hc : v.childAt E = some c) (hc' : v'.childAt E' = some c')
    (hvis' : v'.visibleChildAt E' = some c') (hnf : NotFolded v) (hnf' : NotFolded v')
    (hup : v.upToFoldedChildAt E = some c ∨ v.visibleChildAt E = none)
    (ih : c.InvisibleKeptAt D Δ Γ c') :
    ∀ R s w', Read c' R (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w') → w'.toBC = s.τ_c →
      ¬ v'.VisibleAlong (E' :: R) →
      ∃ nh, v.KeptBorrowAt v' (E' :: R) s nh ∨ v'.EvidenceBorrowAt D Δ Γ (E' :: R) s nh := by
  intro R s w' hr hw hn
  obtain ⟨nh, h | h⟩ := ih R s w' hr hw (invis_child hvis' hn)
  · rcases hup with hup | -
    · exact ⟨nh, .inl (kept_lift hc hc' (fun _ hf => absurd hf (not_foldedHiding hnf))
        (fun h₁ h₂ => ⟨h₁, hup, (notHiding_of_notFolded hc' hnf' h₂).2⟩) h)⟩
    · exact ⟨false, .inl (kept_lift hc hc' (fun _ hf => absurd hf (not_foldedHiding hnf))
        (fun h₁ => absurd h₁ Bool.false_ne_true) h)⟩
  · exact ⟨nh, .inr (evidence_lift (fun h₁ h₂ => ⟨h₁, (notHiding_of_notFolded hc' hnf' h₂).2⟩)
      h)⟩

/-- The borrows below a child the target wraps around a value the source steps to. -/
theorem wrap_lift {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v v' c' : Value}
    {E' : PathElem} (hc' : v'.childAt E' = some c') (hnf' : NotFolded v')
    (ih : v.InvisibleKeptAt D Δ Γ c') :
    ∀ R s w', Read c' R (.mutBorrow s.ℓ s.α₀ s.α s.τ_p_0 s.τ_p w') → w'.toBC = s.τ_c →
      ¬ c'.VisibleAlong R →
      ∃ nh, v.KeptBorrowAt v' (E' :: R) s nh ∨ v'.EvidenceBorrowAt D Δ Γ (E' :: R) s nh := by
  intro R s w' hr hw hn
  obtain ⟨nh, h | h⟩ := ih R s w' hr hw hn
  · exact ⟨nh, .inl (kept_wrap hc' hnf' h)⟩
  · exact ⟨nh, .inr (evidence_lift (fun h₁ h₂ => ⟨h₁, (notHiding_of_notFolded hc' hnf' h₂).2⟩)
      h)⟩

/-- The source unwrapped: the target steps from a child of the source. -/
theorem unwrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v c v' : Value} {E : PathElem}
    (hc : v.childAt E = some c) (hnf : NotFolded v)
    (hup : v.upToFoldedChildAt E = some c ∨ v.visibleChildAt E = none)
    (ih : c.InvisibleKeptAt D Δ Γ v') : v.InvisibleKeptAt D Δ Γ v' := by
  intro P' s w' hr hw hn
  obtain ⟨nh, h | h⟩ := ih P' s w' hr hw hn
  · rcases hup with hup | -
    · exact ⟨nh, .inl (kept_unwrap hc hnf (fun h₁ => ⟨h₁, hup⟩) h)⟩
    · exact ⟨false, .inl (kept_unwrap hc hnf (fun h₁ => absurd h₁ Bool.false_ne_true) h)⟩
  · exact ⟨nh, .inr h⟩

theorem trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v₀ v₁ v₂ : Value}
    (h₁ : v₀.InvisibleKeptAt D Δ Γ v₁) (h₂ : v₁.InvisibleKeptAt D Δ Γ v₂) :
    v₀.InvisibleKeptAt D Δ Γ v₂ := by
  intro P₂ s w₂ hr₂ hw₂ hn₂
  obtain ⟨nh₂, h | h⟩ := h₂ P₂ s w₂ hr₂ hw₂ hn₂
  · obtain ⟨P₁, w₁, hr₁, hn₁, hw₁, hh₁, hnh₁⟩ := h
    obtain ⟨nh₁, h' | h'⟩ := h₁ P₁ s w₁ hr₁ hw₁ hn₁
    · obtain ⟨P₀, w₀, hr₀, hn₀, hw₀, hh₀, hnh₀⟩ := h'
      refine ⟨nh₁ && nh₂, .inl ⟨P₀, w₀, hr₀, hn₀, hw₀, fun a h => hh₁ a (hh₀ a h), fun hb h => ?_⟩⟩
      rw [Bool.and_eq_true] at hb
      exact hnh₀ hb.1 (hnh₁ hb.2 h)
    · refine ⟨nh₁ && nh₂, .inr (evidence_mono (fun hb h => ?_) h')⟩
      rw [Bool.and_eq_true] at hb
      exact ⟨hb.1, hnh₁ hb.2 h⟩
  · exact ⟨nh₂, .inr h⟩

/-- The source and the target share their single child, which BC does not see in the source. -/
theorem same_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v v' c : Value}
    {E : PathElem} (hch : ∀ e d, v'.childAt e = some d → e = E ∧ d = c)
    (hc : v.childAt E = some c) (hc' : v'.childAt E = some c) (hn : v.visibleChildAt E = none)
    (hnf : NotFolded v) (hnf' : NotFolded v')
    (hup : v'.upToFoldedChildAt E = some c → v.upToFoldedChildAt E = some c) :
    v.InvisibleKeptAt D Δ Γ v' := by
  refine dispatch hch fun R s w' hr hw _ => ⟨true, .inl ⟨E :: R, w', Read.cons_iff.mpr ⟨c, hc, hr⟩,
    invis_hidden hn, hw, fun _ hH => ?_, fun _ h => ?_⟩⟩
  · rcases (hiding_cons hc).mp hH with hf | hf
    · exact absurd hf (not_foldedHiding hnf)
    · exact (hiding_cons hc').mpr (.inr hf)
  · obtain ⟨hu, h'⟩ := notHiding_of_notFolded hc' hnf' h
    exact (notHiding_cons hc).mpr (.inr ⟨hup hu, h'⟩)

theorem refl_at {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (v : Value) :
    v.InvisibleKeptAt D Δ Γ v :=
  fun _ _ _ hr hw hn => ⟨true, .inl (kept_refl hr hw hn)⟩

theorem tuple_case {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (ih : ∀ k (hk : k < vs.length) (hk' : k < vs'.length), vs[k].InvisibleKeptAt D Δ Γ vs'[k]) :
    (Value.tuple vs).InvisibleKeptAt D Δ Γ (.tuple vs') := by
  intro P' s w' hr hw hn
  cases P' with
  | nil => exact absurd (Value.visibleAlong_nil _) hn
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      cases e with
      | field k =>
          simp only [Value.childAt] at hd
          obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hd
          have hk : k < vs.length := hlen ▸ hk'
          have hnf : NotFolded (Value.tuple vs) := fun _ _ _ _ _ _ _ _ h => by cases h
          have hnf' : NotFolded (Value.tuple vs') := fun _ _ _ _ _ _ _ _ h => by cases h
          exact visible_lift (E := .field k) (E' := .field k)
            (by simp [Value.childAt, List.getElem?_eq_getElem hk])
            (by simp [Value.childAt, List.getElem?_eq_getElem hk'])
            (by simp [Value.visibleChildAt, List.getElem?_eq_getElem hk']) hnf hnf'
            (.inl (by simp [Value.upToFoldedChildAt, List.getElem?_eq_getElem hk]))
            (ih k hk hk') R s w' hrd hw hn
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd

theorem adt_case {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {T : String} {n : Nat}
    {cons cons' : Bool} {αs? αs'? : Option AdtHeader} {τs τs' : List BC.Ty}
    {vs vs' : List Value} {ηs : List Lifetime} {ζ ζ' : Option Lifetime} {φ φ' : Bool}
    (hη : ηs ≠ [] → cons = false ∧ cons' = false) (hlen : vs.length = vs'.length)
    (hev : cons' = false → ∀ k (hk : k < vs'.length), HidingEvidence D Δ Γ vs'[k])
    (hcl : (Value.adt T n cons αs? τs vs ηs ζ φ).UnfoldedClean)
    (hsc : ∀ k (hk : k < vs.length) (hk' : k < vs'.length),
      vs[k].UnfoldedClean → vs'[k].UnfoldedClean)
    (ih : ∀ k (hk : k < vs.length) (hk' : k < vs'.length),
      vs[k].UnfoldedClean → vs[k].InvisibleKeptAt D Δ Γ vs'[k]) :
    (Value.adt T n cons αs? τs vs ηs ζ φ).InvisibleKeptAt D Δ Γ
      (.adt T n cons' αs'? τs' vs' ηs ζ' φ') := by
  have hclk : ∀ k (hk : k < vs.length), vs[k].UnfoldedClean := fun k hk =>
    UnfoldedClean.child (e := .field k) hcl (by simp [Value.childAt, List.getElem?_eq_getElem hk])
  intro P' s w' hr hw hn
  cases P' with
  | nil => exact absurd (Value.visibleAlong_nil _) hn
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      cases e with
      | field k =>
          simp only [Value.childAt] at hd
          obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hd
          have hk : k < vs.length := hlen ▸ hk'
          have hc : (Value.adt T n cons αs? τs vs ηs ζ φ).childAt (.field k) = some vs[k] := by
            simp [Value.childAt, List.getElem?_eq_getElem hk]
          have hc' : (Value.adt T n cons' αs'? τs' vs' ηs ζ' φ').childAt (.field k) =
              some vs'[k] := by
            simp [Value.childAt, List.getElem?_eq_getElem hk']
          by_cases hvis : vs'[k].VisibleAlong R
          · cases cons' with
            | true =>
                exact absurd (Value.visibleAlong_cons.mpr ⟨_,
                  by simp [Value.visibleChildAt, List.getElem?_eq_getElem hk'], hvis⟩) hn
            | false =>
                exact ⟨false, .inr ⟨vs'[k], R, w', hev rfl k hk', hsc k hk hk' (hclk k hk), hvis, hrd, hw,
                  fun h => absurd h Bool.false_ne_true⟩⟩
          · obtain ⟨nh, h | h⟩ := ih k hk hk' (hclk k hk) R s w' hrd hw hvis
            · refine ⟨nh, .inl (kept_lift hc hc' (fun _ hf => ?_) (fun h₁ h₂ => ?_) h)⟩
              · obtain ⟨Tau, n', αs, τs₀, υs, ηs', ζ₀, φ₀, heq, hmem⟩ := hf
                cases heq
                obtain ⟨-, rfl⟩ := hη (List.ne_nil_of_mem hmem)
                exact (hiding_cons hc').mpr (.inl ⟨_, _, _, _, _, _, _, _, rfl, hmem⟩)
              · rcases (notHiding_cons hc').mp h₂ with
                  ⟨_, _, _, _, _, _, _, _, _, _, _, _, hv⟩ | ⟨-, h₃⟩
                · exact absurd hv hvis
                · exact ⟨h₁, by simp [Value.upToFoldedChildAt, List.getElem?_eq_getElem hk], h₃⟩
            · refine ⟨nh, .inr (evidence_lift (fun h₁ h₂ => ?_) h)⟩
              rcases (notHiding_cons hc').mp h₂ with
                ⟨_, _, _, _, _, _, _, _, _, _, _, _, hv⟩ | ⟨-, h₃⟩
              · exact absurd hv hvis
              · exact ⟨h₁, h₃⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd

end InvisibleBorrowsAt


open InvisibleBorrowsAt UnfoldedClean in
/-- **Invisible positions under LLBCα subtyping, positionally.** -/
theorem Subtype.invisibleKeptAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype D Δ Γ Α Λ v v') (hcl : v.UnfoldedClean) : v.InvisibleKeptAt D Δ Γ v' := by
  revert hcl
  induction h with
  | refl he =>
      subst he
      exact fun _ => refl_at _
  | transRule h₁ _ ih₁ ih₂ =>
      exact fun hcl => InvisibleBorrowsAt.trans (ih₁ hcl) (ih₂ (h₁.unfoldedClean hcl))
  | literalValue hv hv' =>
      subst hv hv'
      exact fun _ => dispatch_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | mutBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      exact fun hcl => dispatch (E' := .deref) (fun e d h => by
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (visible_lift (E := .deref) rfl rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) (.inl rfl) (ih (child (e := .deref) hcl rfl)))
  | deadMutBorrow hv hv' =>
      subst hv hv'
      cases ‹Option Value› with
      | none =>
          exact fun _ => dispatch_leaf fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      | some w =>
          exact fun _ => same_hidden (E := .bot) (fun e d h => by
              cases e with
              | bot =>
                  simp only [Value.childAt, Option.some.injEq] at h
                  exact ⟨rfl, h.symm⟩
              | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
            rfl rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun h => by simp [Value.upToFoldedChildAt] at h)
  | cyclicMutBorrow hv hv' =>
      subst hv hv'
      exact fun _ => same_hidden (E := .cycle) (fun e d h => by
          cases e with
          | cycle =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h)
        rfl rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
        (fun h => by simp [Value.upToFoldedChildAt] at h)
  | pinnedMutBorrow hv hv' =>
      subst hv hv'
      exact fun _ => same_hidden (E := .deref) (fun e d h => by
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        rfl rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
        (fun h => by simp [Value.upToFoldedChildAt] at h)
  | shrBorrow hv hv' =>
      subst hv hv'
      exact fun _ => dispatch_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | deadShrBorrow hv hv' =>
      subst hv hv'
      cases ‹Option Value› with
      | none =>
          exact fun _ => dispatch_leaf fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      | some w =>
          exact fun _ => same_hidden (E := .bot) (fun e d h => by
              cases e with
              | bot =>
                  simp only [Value.childAt, Option.some.injEq] at h
                  exact ⟨rfl, h.symm⟩
              | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
            rfl rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun h => by simp [Value.upToFoldedChildAt] at h)
  | mutLoan hv hv' =>
      subst hv hv'
      exact fun _ => dispatch_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | cyclicMutLoan hv hv' =>
      subst hv hv'
      exact fun _ => dispatch_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | virtualMutLoan hv hv' _ _ hsub _ _ hf ih =>
      subst hv hv'
      exact fun hcl => dispatch (E' := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (hidden_in rfl (fun _ _ _ _ _ _ _ _ h => by cases h) rfl (.forgettable hf)
          (hsub.unfoldedClean (child (e := .loan) hcl rfl))
          (hidden_lift (E := .loan) rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h) rfl (ih (child (e := .loan) hcl rfl))))
  | fakeMutLoan hv hv' _ _ ih =>
      subst hv hv'
      exact fun hcl => dispatch (E' := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (visible_lift (E := .loan) rfl rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) (.inl rfl) (ih (child (e := .loan) hcl rfl)))
  | @virtualMutLoanDeadLeft _ _ _ _ _ _ _ τ_f τ_s vl hv _ hlen h0 hlast hsubs _ ih =>
      subst hv
      intro hcl
      have hcl₀ : (vl[0]'(by omega)).UnfoldedClean := by
        simp only [h0]
        exact child (e := .loan) hcl rfl
      have hchain : ∀ i (hi : i < vl.length),
          vl[i].UnfoldedClean ∧ (vl[0]'(by omega)).InvisibleKeptAt D Δ Γ vl[i] := by
        intro i
        induction i with
        | zero => intro _; exact ⟨hcl₀, refl_at _⟩
        | succ i ihi =>
            intro hi
            have hi' : i < (τ_f :: τ_s).length := by
              simp only [List.length_cons] at hlen ⊢
              omega
            obtain ⟨hc, hk⟩ := ihi (by omega)
            exact ⟨(hsubs i hi').unfoldedClean hc,
              InvisibleBorrowsAt.trans hk (ih i hi' hc)⟩
      have hk := (hchain ((τ_f :: τ_s).length) (by omega)).2
      rw [hlast] at hk
      simp only [h0] at hk
      exact unwrap (E := .loan) rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (.inr rfl) hk
  | fakeMutLoanDeadLeft hv _ _ ih =>
      subst hv
      exact fun hcl => unwrap (E := .loan) rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (.inl rfl)
        (ih (child (e := .loan) hcl rfl))
  | shrLoan hv hv' _ _ _ ih =>
      subst hv hv'
      exact fun hcl => dispatch (E' := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (visible_lift (E := .loan) rfl rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) (.inl rfl) (ih (child (e := .loan) hcl rfl)))
  | resBorrow hv hv' =>
      subst hv hv'
      exact fun _ => dispatch_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | cyclicResBorrow hv hv' =>
      subst hv hv'
      exact fun _ => dispatch_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | activatedResBorrow hv hv' _ hsub htyped ih =>
      subst hv hv'
      exact fun hcl => dispatch (E' := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (hidden_in_kept rfl rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) rfl (.activatedBorrow htyped)
          (hsub.unfoldedClean (child (e := .loan) hcl rfl))
          (hidden_lift (E := .loan) rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h) rfl (ih (child (e := .loan) hcl rfl))))
  | activatedResBorrowLeft hv _ _ _ ih =>
      subst hv
      exact fun hcl => unwrap (E := .loan) rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (.inr rfl)
        (ih (child (e := .loan) hcl rfl))
  | activatedResBorrowRight hv' htyped =>
      subst hv'
      exact fun hcl => dispatch (E' := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (hidden_in rfl (fun _ _ _ _ _ _ _ _ h => by cases h) rfl (.activatedBorrow htyped) hcl
          (wrap_lift rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (refl_at _)))
  | @resLoan _ _ _ _ _ _ res res' vis vis' ℓ α₀ β₀ α α' β β' τ_p τ'_p τ_f τs τs' hv hv'
      _ _ _ hsub _ _ _ hf _ _ ih =>
      subst hv hv'
      cases res' with
      | true =>
          cases res with
          | true =>
              exact fun hcl => dispatch (E' := .loan) (fun e d h => by
                  cases e with
                  | loan =>
                      simp only [Value.childAt, Option.some.injEq] at h
                      exact ⟨rfl, h.symm⟩
                  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
                (visible_lift (E := .loan) rfl rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
                  (fun _ _ _ _ _ _ _ _ h => by cases h) (.inl rfl) (ih (child (e := .loan) hcl rfl)))
          | false =>
              exact fun hcl => dispatch (E' := .loan) (fun e d h => by
                  cases e with
                  | loan =>
                      simp only [Value.childAt, Option.some.injEq] at h
                      exact ⟨rfl, h.symm⟩
                  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
                (visible_lift (E := .loan) rfl rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
                  (fun _ _ _ _ _ _ _ _ h => by cases h) (.inr rfl) (ih (child (e := .loan) hcl rfl)))
      | false =>
          exact fun hcl => dispatch (E' := .loan) (fun e d h => by
              cases e with
              | loan =>
                  simp only [Value.childAt, Option.some.injEq] at h
                  exact ⟨rfl, h.symm⟩
              | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
            (hidden_in rfl (fun _ _ _ _ _ _ _ _ h => by cases h) rfl (.forgettable (hf rfl))
          (hsub.unfoldedClean (child (e := .loan) hcl rfl))
              (hidden_lift (E := .loan) rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
                (fun _ _ _ _ _ _ _ _ h => by cases h) rfl (ih (child (e := .loan) hcl rfl))))
  | cyclicResLoan hv hv' =>
      subst hv hv'
      exact fun _ => same_hidden (E := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        rfl rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
        (fun h => by simp [Value.upToFoldedChildAt] at h)
  | activatedResLoan hv hv' _ _ hsub htyped ih =>
      subst hv hv'
      exact fun hcl => dispatch (E' := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (hidden_in rfl (fun _ _ _ _ _ _ _ _ h => by cases h) rfl (.activatedLoan htyped)
          (hsub.unfoldedClean (child (e := .loan) hcl rfl))
          (hidden_lift (E := .loan) rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h) rfl (ih (child (e := .loan) hcl rfl))))
  | activatedResLoanLeft hv _ _ _ _ ih =>
      subst hv
      exact fun hcl => unwrap (E := .loan) rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (.inr rfl)
        (ih (child (e := .loan) hcl rfl))
  | activatedResLoanRight hv' _ _ _ htyped =>
      subst hv'
      exact fun hcl => dispatch (E' := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (hidden_in rfl (fun _ _ _ _ _ _ _ _ h => by cases h) rfl (.activatedLoan htyped) hcl
          (wrap_lift rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (refl_at _)))
  | box hv hv' _ ih =>
      subst hv hv'
      exact fun hcl => dispatch (E' := .deref) (fun e d h => by
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (visible_lift (E := .deref) rfl rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) (.inl rfl) (ih (child (e := .deref) hcl rfl)))
  | fnPtr hv hv' =>
      subst hv hv'
      exact fun _ => dispatch_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | bot hv hv' hsub hf _ ih =>
      subst hv hv'
      exact fun hcl => dispatch (E' := .bot) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (hidden_in rfl (fun _ _ _ _ _ _ _ _ h => by cases h) rfl (.forgettable hf)
          (hsub.unfoldedClean hcl)
          (wrap_lift rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (ih hcl)))
  | botBotEmpty hv hv' =>
      subst hv hv'
      exact fun _ => dispatch_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | botBotValue hv hv' _ hsub hf _ ih =>
      subst hv hv'
      exact fun hcl => dispatch (E' := .bot) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (hidden_in rfl (fun _ _ _ _ _ _ _ _ h => by cases h) rfl (.forgettable hf)
          (hsub.unfoldedClean (child (e := .bot) hcl rfl))
          (hidden_lift (E := .bot) rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h) rfl (ih (child (e := .bot) hcl rfl))))
  | deadMutBorrowValue hv hv' _ _ _ hsub hf _ ih | deadShrBorrowValue hv hv' _ _ hsub hf _ ih =>
      subst hv hv'
      exact fun hcl => dispatch (E' := .bot) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (hidden_in rfl (fun _ _ _ _ _ _ _ _ h => by cases h) rfl (.forgettable hf)
          (hsub.unfoldedClean (child (e := .bot) hcl rfl))
          (hidden_lift (E := .bot) rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h) rfl (ih (child (e := .bot) hcl rfl))))
  | mutBorrowDeadRight hv' _ hsub hf _ _ ih | shrBorrowDeadRight hv' _ hsub hf _ ih =>
      subst hv'
      exact fun hcl => dispatch (E' := .bot) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (hidden_in rfl (fun _ _ _ _ _ _ _ _ h => by cases h) rfl (.forgettable hf)
          (hsub.unfoldedClean hcl)
          (wrap_lift rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (ih hcl)))
  | shrLoanDeadLeft hv _ _ ih =>
      subst hv
      exact fun hcl => unwrap (E := .loan) rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (.inl rfl)
        (ih (child (e := .loan) hcl rfl))
  | virtualMutLoanRight hv hv' _ hsub hf _ _ ih =>
      subst hv hv'
      exact fun hcl => dispatch (E' := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (hidden_in rfl (fun _ _ _ _ _ _ _ _ h => by cases h) rfl (.forgettable hf)
          (hsub.unfoldedClean hcl)
          (wrap_lift rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (ih hcl)))
  | fakeMutLoanRight hv hv' _ ih =>
      subst hv hv'
      exact fun hcl => dispatch (E' := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        fun R s w' hr hw hn => wrap_lift rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (ih hcl) R s w' hr hw
          (invis_child rfl hn)
  | shrLoanRight hv hv' _ _ _ _ ih =>
      subst hv hv'
      exact fun hcl => dispatch (E' := .loan) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        fun R s w' hr hw hn => wrap_lift rfl (fun _ _ _ _ _ _ _ _ h => by cases h) (ih hcl) R s w' hr hw
          (invis_child rfl hn)
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      exact fun hcl => tuple_case hlen fun k hk _ => ih k hk
        (child (e := .field k) hcl (by simp [Value.childAt, List.getElem?_eq_getElem hk]))
  | adt hv hv' _ _ _ _ _ hη _ _ _ hlen hsubs hfold ih =>
      subst hv hv'
      refine fun hcl => adt_case hη hlen (fun hc k hk => ?_) hcl
        (fun k hk _ => (hsubs k hk).unfoldedClean) fun k hk _ => ih k hk
      obtain ⟨T_d, αs', -, -, -, hdecl, -, -, -, htyped⟩ := hfold hc
      exact HidingEvidence.foldedField_subst hdecl (htyped _ rfl k hk)
  | symbolicElim hv hv' =>
      subst hv hv'
      exact fun _ => dispatch_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | symbolicSubtype hv hv' =>
      subst hv hv'
      exact fun _ => dispatch_leaf fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | ifThenElse hs ht _ _ ih =>
      subst hs ht
      exact fun hcl => dispatch (E' := .ifThenElse) (fun e d h => by
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at h)
        (visible_lift (E := .ifThenElse) rfl rfl rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) (.inl rfl) (ih (child (e := .ifThenElse) hcl rfl)))


/-! ### Origin of the mutable borrows -/

/-- Every mutable borrow of `v'` is a mutable borrow of `v` with the same loan, initial
    lifetime and initial promise. -/
def Value.MutBorrowInitOrigin (v v' : Value) : Prop :=
  ∀ (P' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w' : Value), Read v' P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
    ∃ (P : PathElems) (α₁ : Option Lifetime) (τ_p₁ : BC.Ty) (w : Value),
      Read v P (.mutBorrow ℓ α₀ α₁ τ_p_0 τ_p₁ w)

namespace MutBorrowInitOrigin

theorem refl (v : Value) : v.MutBorrowInitOrigin v :=
  fun P' _ _ α _ τ_p w' hr => ⟨P', α, τ_p, w', hr⟩

theorem trans {v₀ v₁ v₂ : Value} (h₁ : v₀.MutBorrowInitOrigin v₁)
    (h₂ : v₁.MutBorrowInitOrigin v₂) : v₀.MutBorrowInitOrigin v₂ := by
  intro P₂ ℓ α₀ α τ_p_0 τ_p w₂ hr
  obtain ⟨P₁, α₁, τ₁, w₁, hr₁⟩ := h₂ P₂ ℓ α₀ α τ_p_0 τ_p w₂ hr
  exact h₁ P₁ ℓ α₀ α₁ τ_p_0 τ₁ w₁ hr₁

/-- The borrows below a child the source steps to from one of its children. -/
theorem lift {v c c' : Value} {E : PathElem} (hc : v.childAt E = some c)
    (ih : c.MutBorrowInitOrigin c') :
    ∀ (P' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w' : Value), Read c' P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ∃ (P : PathElems) (α₁ : Option Lifetime) (τ_p₁ : BC.Ty) (w : Value),
        Read v P (.mutBorrow ℓ α₀ α₁ τ_p_0 τ_p₁ w) := by
  intro P' ℓ α₀ α τ_p_0 τ_p w' hr
  obtain ⟨P, α₁, τ₁, w, hrP⟩ := ih P' ℓ α₀ α τ_p_0 τ_p w' hr
  exact ⟨E :: P, α₁, τ₁, w, Read.cons_iff.mpr ⟨c, hc, hrP⟩⟩

/-- A target that is not a mutable borrow and has a single child. -/
theorem single {v v' c' : Value} {E : PathElem}
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w')
    (hch : ∀ e d, v'.childAt e = some d → e = E ∧ d = c')
    (h : ∀ (P' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value), Read c' P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ∃ (P : PathElems) (α₁ : Option Lifetime) (τ_p₁ : BC.Ty) (w : Value),
        Read v P (.mutBorrow ℓ α₀ α₁ τ_p_0 τ_p₁ w)) :
    v.MutBorrowInitOrigin v' := by
  intro P' ℓ α₀ α τ_p_0 τ_p w' hr
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot _ _ _ _ _ _)
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := hch e d hd
      exact h R ℓ α₀ α τ_p_0 τ_p w' hrd

theorem leaf {v v' : Value} (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w')
    (h : ∀ e, v'.childAt e = none) : v.MutBorrowInitOrigin v' := by
  intro P' ℓ α₀ α τ_p_0 τ_p w' hr
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot _ _ _ _ _ _)
  | cons e R =>
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hr
      rw [h e] at hd
      cases hd

theorem unwrap {v c v' : Value} {E : PathElem} (hc : v.childAt E = some c)
    (ih : c.MutBorrowInitOrigin v') : v.MutBorrowInitOrigin v' :=
  lift hc ih

/-- Fields of a tuple or ADT value, pointwise. -/
theorem fields {v v' : Value} {vs vs' : List Value}
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w')
    (hc : ∀ k, v.childAt (.field k) = vs[k]?) (hc' : ∀ k, v'.childAt (.field k) = vs'[k]?)
    (hother : ∀ e, (∀ k, e ≠ .field k) → v'.childAt e = none)
    (hlen : vs.length = vs'.length)
    (ih : ∀ k (hk : k < vs.length) (hk' : k < vs'.length), vs[k].MutBorrowInitOrigin vs'[k]) :
    v.MutBorrowInitOrigin v' := by
  intro P' ℓ α₀ α τ_p_0 τ_p w' hr
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot _ _ _ _ _ _)
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      by_cases he : ∃ k, e = .field k
      · obtain ⟨k, rfl⟩ := he
        rw [hc'] at hd
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hd
        have hk : k < vs.length := hlen ▸ hk'
        exact lift (E := .field k) (by rw [hc, List.getElem?_eq_getElem hk]) (ih k hk hk')
          R ℓ α₀ α τ_p_0 τ_p w' hrd
      · rw [hother e (fun k h => he ⟨k, h⟩)] at hd
        cases hd

end MutBorrowInitOrigin

open MutBorrowInitOrigin in
/-- **LLBCα subtyping creates no mutable borrow**: every mutable borrow of the target is one of
    the source with the same loan, initial lifetime and initial promise. -/
theorem Subtype.mutBorrowInitOrigin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype D Δ Γ Α Λ v v') : v.MutBorrowInitOrigin v' := by
  induction h with
  | refl he =>
      subst he
      exact MutBorrowInitOrigin.refl _
  | transRule _ _ ih₁ ih₂ => exact MutBorrowInitOrigin.trans ih₁ ih₂
  | literalValue hv hv' =>
      subst hv hv'
      exact leaf (fun _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | mutBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      intro P' ℓ α₀ α τ_p_0 τ_p w' hr
      cases P' with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          exact ⟨[], _, _, _, .base rfl rfl⟩
      | cons e R =>
          obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              exact lift (E := .deref) rfl ih R ℓ α₀ α τ_p_0 τ_p w' hrd
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd
  | deadMutBorrow hv hv' =>
      subst hv hv'
      cases ‹Option Value› with
      | none =>
          exact leaf (fun _ _ _ _ _ _ h => by cases h) fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      | some w =>
          exact single (E := .bot) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
              cases e with
              | bot =>
                  simp only [Value.childAt, Option.some.injEq] at h
                  exact ⟨rfl, h.symm⟩
              | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
            (lift (E := .bot) rfl (MutBorrowInitOrigin.refl _))
  | cyclicMutBorrow hv hv' =>
      subst hv hv'
      exact single (E := .cycle) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | cycle =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h)
        (lift (E := .cycle) rfl (MutBorrowInitOrigin.refl _))
  | pinnedMutBorrow hv hv' =>
      subst hv hv'
      exact single (E := .deref) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (lift (E := .deref) rfl (MutBorrowInitOrigin.refl _))
  | shrBorrow hv hv' =>
      subst hv hv'
      exact leaf (fun _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | deadShrBorrow hv hv' =>
      subst hv hv'
      cases ‹Option Value› with
      | none =>
          exact leaf (fun _ _ _ _ _ _ h => by cases h) fun e => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      | some w =>
          exact single (E := .bot) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
              cases e with
              | bot =>
                  simp only [Value.childAt, Option.some.injEq] at h
                  exact ⟨rfl, h.symm⟩
              | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
            (lift (E := .bot) rfl (MutBorrowInitOrigin.refl _))
  | mutLoan hv hv' =>
      subst hv hv'
      exact leaf (fun _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | cyclicMutLoan hv hv' =>
      subst hv hv'
      exact leaf (fun _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | virtualMutLoan hv hv' _ _ _ _ _ _ ih =>
      subst hv hv'
      exact single (E := .loan) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (lift (E := .loan) rfl ih)
  | fakeMutLoan hv hv' _ _ ih =>
      subst hv hv'
      exact single (E := .loan) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (lift (E := .loan) rfl ih)
  | @virtualMutLoanDeadLeft _ _ _ _ _ _ _ τ_f τ_s vl hv _ hlen h0 hlast _ _ ih =>
      subst hv
      have hchain : ∀ i (hi : i < vl.length), (vl[0]'(by omega)).MutBorrowInitOrigin vl[i] := by
        intro i
        induction i with
        | zero => intro _; exact MutBorrowInitOrigin.refl _
        | succ i ihi =>
            intro hi
            exact MutBorrowInitOrigin.trans (ihi (by omega))
              (ih i (by simp only [List.length_cons] at hlen ⊢; omega))
      have hk := hchain ((τ_f :: τ_s).length) (by omega)
      rw [hlast] at hk
      simp only [h0] at hk
      exact unwrap (E := .loan) rfl hk
  | fakeMutLoanDeadLeft hv _ _ ih =>
      subst hv
      exact unwrap (E := .loan) rfl ih
  | shrLoan hv hv' _ _ _ ih =>
      subst hv hv'
      exact single (E := .loan) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (lift (E := .loan) rfl ih)
  | resBorrow hv hv' =>
      subst hv hv'
      exact leaf (fun _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | cyclicResBorrow hv hv' =>
      subst hv hv'
      exact leaf (fun _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | activatedResBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      exact single (E := .loan) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (lift (E := .loan) rfl ih)
  | activatedResBorrowLeft hv _ _ _ ih =>
      subst hv
      exact unwrap (E := .loan) rfl ih
  | activatedResBorrowRight hv' _ =>
      subst hv'
      exact single (E := .loan) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (MutBorrowInitOrigin.refl _)
  | resLoan hv hv' _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv hv'
      exact single (E := .loan) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (lift (E := .loan) rfl ih)
  | cyclicResLoan hv hv' =>
      subst hv hv'
      exact single (E := .loan) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (lift (E := .loan) rfl (MutBorrowInitOrigin.refl _))
  | activatedResLoan hv hv' _ _ _ _ ih =>
      subst hv hv'
      exact single (E := .loan) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (lift (E := .loan) rfl ih)
  | activatedResLoanLeft hv _ _ _ _ ih =>
      subst hv
      exact unwrap (E := .loan) rfl ih
  | activatedResLoanRight hv' _ _ _ _ =>
      subst hv'
      exact single (E := .loan) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (MutBorrowInitOrigin.refl _)
  | box hv hv' _ ih =>
      subst hv hv'
      exact single (E := .deref) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (lift (E := .deref) rfl ih)
  | fnPtr hv hv' =>
      subst hv hv'
      exact leaf (fun _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | bot hv hv' _ _ _ ih =>
      subst hv hv'
      exact single (E := .bot) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h) ih
  | botBotEmpty hv hv' =>
      subst hv hv'
      exact leaf (fun _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | botBotValue hv hv' _ _ _ _ ih =>
      subst hv hv'
      exact single (E := .bot) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (lift (E := .bot) rfl ih)
  | deadMutBorrowValue hv hv' _ _ _ _ _ _ ih | deadShrBorrowValue hv hv' _ _ _ _ _ ih =>
      subst hv hv'
      exact single (E := .bot) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (lift (E := .bot) rfl ih)
  | mutBorrowDeadRight hv' _ _ _ _ _ ih | shrBorrowDeadRight hv' _ _ _ _ ih =>
      subst hv'
      exact single (E := .bot) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h) ih
  | shrLoanDeadLeft hv _ _ ih =>
      subst hv
      exact unwrap (E := .loan) rfl ih
  | virtualMutLoanRight hv hv' _ _ _ _ _ ih =>
      subst hv hv'
      exact single (E := .loan) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) ih
  | fakeMutLoanRight hv hv' _ ih =>
      subst hv hv'
      exact single (E := .loan) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) ih
  | shrLoanRight hv hv' _ _ _ _ ih =>
      subst hv hv'
      exact single (E := .loan) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h) ih
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      exact fields (fun _ _ _ _ _ _ h => by cases h) (fun _ => rfl) (fun _ => rfl)
        (fun e he => by
          cases e with
          | field k => exact absurd rfl (he k)
          | var | deref | loan | cycle | bot | ifThenElse => rfl)
        hlen fun k hk _ => ih k hk
  | adt hv hv' _ _ _ _ _ _ _ _ _ hlen _ _ ih =>
      subst hv hv'
      exact fields (fun _ _ _ _ _ _ h => by cases h) (fun _ => rfl) (fun _ => rfl)
        (fun e he => by
          cases e with
          | field k => exact absurd rfl (he k)
          | var | deref | loan | cycle | bot | ifThenElse => rfl)
        hlen fun k hk _ => ih k hk
  | symbolicElim hv hv' =>
      subst hv hv'
      exact leaf (fun _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | symbolicSubtype hv hv' =>
      subst hv hv'
      exact leaf (fun _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | ifThenElse hs ht _ _ ih =>
      subst hs ht
      exact single (E := .ifThenElse) (fun _ _ _ _ _ _ h => by cases h) (fun e d h => by
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at h)
        (lift (E := .ifThenElse) rfl ih)


end BorrowCheck.LLBCA

end
