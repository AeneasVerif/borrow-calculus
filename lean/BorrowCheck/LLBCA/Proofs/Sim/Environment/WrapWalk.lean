module

public import BorrowCheck.LLBCA.WellFormed
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Linkage
public import BorrowCheck.LLBCA.Proofs.Subtyping

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # The eager ⊥-wrap of a folded field (proof layer, frame-generic)

`reports/bc3-assess-typedcontainer.md` §3, `reports/bc3-refute-postwrap.md` §3: the wrap of a live
borrow inside a folded value at a `⊥` region of the field typing is the LLBCα subtyping
Subtype-Adt (folded → folded, header kept) with Subtype-Bot at the field. This file gives the
pure LLBCα legality of one wrap; no `frozen_kill_steps` clause is involved.

The `⊥`-region premise is pinned to the field typing premise of Subtype-Adt for a folded target:
the declared field types `fieldTypes n αs τs ηs` of the constructor, in the context `kill(Γ, ζ)`,
admit the annotated bottom `⊥ τ_b` at the wrapped field (and the other fields keep theirs). -/

/-- **One wrap of a folded field under `⊥`** (Subtype-Adt folded→folded + Subtype-Bot): the
    `k`-th field `vs[k]` of a folded ADT value is replaced by `⊥(vs[k]) τ_b`. The premises are
    those of the two rules: `Forgettable(false, vs[k])` and `compat(vs[k], τ_b)` for Subtype-Bot;
    the declaration facts and the field typing of the new fields (`hfty`, the `⊥`-region premise)
    for Subtype-Adt. -/
theorem Subtype.wrapFoldedField {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {τ_b : BC.Ty} {T_d : BC.TypeDecl}
    (hT : D.HasTypeDecl T T_d) (hαs : αs.length = T_d.lifetimes.length)
    (hn : n < T_d.constructors.length) (hηs : ηs.length = (T_d.ctorExists n).length)
    (hfty : ∀ (τf : List BC.Ty), T_d.fieldTypesExists n αs τs (ηs.map some) = τf →
      ∀ j (hj : j < (vs.set k (.bot (some vs[k]) τ_b)).length) (hj' : j < τf.length),
        BC.Subtype D Δ.toBC (Γ.killOpt ζ) Α (vs.set k (.bot (some vs[k]) τ_b))[j].toBC τf[j])
    (hforg : Forgettable D Δ Γ Α false vs[k]) (hcomp : CompatType D vs[k] τ_b) :
    Subtype D Δ Γ Α Λ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ) := by
  refine .adt rfl rfl (by simp) (by simp) rfl (fun j _ => BC.Compat.reflOld rfl)
    (fun _ _ _ _ h h' => ?_) (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => absurd rfl h)
    (by simp) (fun j hj => ?_) (fun _ => ⟨T_d, αs, θ₀, rfl, by simp, hT, hαs, hn, hηs,
      fieldsσ_of_fieldTypesExists hfty⟩)
  · cases h; cases h'
    exact ⟨rfl, .reflOld rfl⟩
  · by_cases hjk : j = k
    · subst hjk
      simp only [List.getElem_set_self]
      exact .bot rfl rfl (.refl rfl) hforg hcomp
    · rw [List.getElem_set_ne (Ne.symm hjk)]
      exact .refl rfl

/-- The wrap keeps the BC view of the folded value (its header). -/
theorem Value.toBC_wrapFoldedField {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (k : Nat) (w : Value) :
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set k w) ηs ζ φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := by
  simp [Value.toBC]

private theorem values_wellFormed_getElem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} :
    ∀ {vs : List Value}, Values.WellFormed D Δ Γ Α vs ad →
      ∀ k (hk : k < vs.length), vs[k].WellFormed D Δ Γ Α ad
  | [], _, k, hk => by simp at hk
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => values_wellFormed_getElem h.2 k (by simpa using hk)

private theorem values_wellFormed_set {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {w : Value} (hw : w.WellFormed D Δ Γ Α ad) :
    ∀ {vs : List Value}, Values.WellFormed D Δ Γ Α vs ad → ∀ k,
      Values.WellFormed D Δ Γ Α (vs.set k w) ad
  | [], _, _ => by simp [Values.WellFormed]
  | _ :: _, h, 0 => ⟨hw, h.2⟩
  | _ :: _, h, k + 1 => ⟨h.1, values_wellFormed_set hw h.2 k⟩

/-- **The wrap of a folded field keeps local well-formedness, and is an LLBCα subtyping**
    (`Subtype.wrapFoldedField`), from the well-formedness of the folded value. The `⊥`-region
    premise `hbot`: the declared type of the wrapped field (in the field typing of the folded
    value, `kill(Γ, ζ)`) is compatible with `τ_b` and admits `⊥ τ_b`. -/
theorem Value.WellFormed.wrapFoldedField {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {ad : Bool} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {τ_b : BC.Ty}
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ Α ad)
    (hk : k < vs.length)
    (hbot : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D (.bot τ_b) (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γ.killOpt ζ) Α (.bot τ_b) (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hforg : Forgettable D Δ Γ Α false vs[k]) (hcomp : CompatType D vs[k] τ_b)
    (hτb : BC.Ty.WellFormed D Δ.toBC τ_b) :
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ).WellFormed
        D Δ Γ Α ad ∧
      Subtype D Δ Γ Α Λ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
        (.adt T n false (some (αs, θ₀)) τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ) := by
  obtain ⟨T_d, hT, hcons, hhdr, hτs, hn, hc1, hc2, hlen, hcompat, hty, hvs, hτwf⟩ := hwf
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hcompat hty
  have hfold := hc2 rfl
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  obtain ⟨hbc, hbs⟩ := hbot T_d hT hk'
  have hwk : vs[k].WellFormed D Δ Γ Α ad := values_wellFormed_getElem hvs k hk
  have hnew : ∀ j (hj : j < (vs.set k (.bot (some vs[k]) τ_b)).length)
      (hj' : j < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      CompatType D (vs.set k (.bot (some vs[k]) τ_b))[j] (T_d.fieldTypesExists n αs τs (ηs.map some))[j] ∧
      HasType D Δ (Γ.killOpt ζ) Α (vs.set k (.bot (some vs[k]) τ_b))[j]
        (T_d.fieldTypesExists n αs τs (ηs.map some))[j] := by
    intro j hj hj'
    by_cases hjk : j = k
    · subst hjk
      simp only [List.getElem_set_self]
      exact ⟨by simpa [CompatType, Value.toBC] using hbc, by simpa [HasType, Value.toBC] using hbs⟩
    · simp only [List.getElem_set_ne (Ne.symm hjk)]
      have hj₀ : j < vs.length := by simpa using hj
      exact ⟨hcompat j hj₀ hj', hty trivial j hj₀ hj'⟩
  refine ⟨⟨T_d, hT, hcons, hhdr, hτs, hn, hc1, hc2, ?_, ?_, ?_, ?_, hτwf⟩, ?_⟩
  · simpa using hlen
  · simpa using fun j hj hj' => (hnew j hj hj').1
  · simpa using fun j hj hj' => (hnew j hj hj').2
  · exact values_wellFormed_set (by unfold Value.WellFormed; exact ⟨hforg, hcomp, hwk, hτb⟩) hvs k
  · exact Subtype.wrapFoldedField hk hT (hhdr αs θ₀ rfl).1 hn hfold.1
      (fun τf hτf j hj hj' => by subst hτf; exact (hnew j hj hj').2) hforg hcomp

private theorem values_allValid_getElem {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      ∀ k (hk : k < vs.length), vs[k].AllValidLifetimes Γ
  | [], _, k, hk => by simp at hk
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => values_allValid_getElem h.2 k (by simpa using hk)

private theorem values_allValid_set {Γ : BC.LftCtx} {w : Value} (hw : w.AllValidLifetimes Γ) :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs → ∀ k,
      Values.AllValidLifetimes Γ (vs.set k w)
  | [], _, _ => by simp [Values.AllValidLifetimes]
  | _ :: _, h, 0 => ⟨hw, h.2⟩
  | _ :: _, h, k + 1 => ⟨h.1, values_allValid_set hw h.2 k⟩

/-- The wrap keeps the validity of the lifetimes (the wrapped field is read through `⊥`). -/
theorem Value.AllValidLifetimes.wrapFoldedField {Γ : BC.LftCtx} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    (τ_b : BC.Ty)
    (h : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AllValidLifetimes Γ) :
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ).AllValidLifetimes
      Γ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, values_allValid_set (w := .bot (some vs[k]) τ_b)
    (by simp only [Value.AllValidLifetimes]; exact values_allValid_getElem h₅ k hk) h₅ k⟩

/-- A node read in the wrapped value that is neither a bottom nor an ADT value is read in the
    original one (the wrap only inserts the `⊥` node). -/
theorem Read.of_wrapFoldedField {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {τ_b : BC.Ty}
    {Q : PathElems} {x : Value}
    (h : Read (.adt T n false (some (αs, θ₀)) τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ) Q x)
    (hxb : ∀ o τ, x ≠ .bot o τ)
    (hxa : ∀ T' n' c' a' τs' vs' ηs' ζ' φ', x ≠ .adt T' n' c' a' τs' vs' ηs' ζ' φ') :
    ∃ Q', Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) Q' x := by
  cases Q with
  | nil => exact absurd (h.det (.base rfl rfl)) (hxa _ _ _ _ _ _ _ _ _)
  | cons e P =>
      obtain ⟨c, hc, hP⟩ := Read.cons_iff.mp h
      cases e with
      | field j =>
          simp only [Value.childAt] at hc
          by_cases hjk : j = k
          · subst hjk
            rw [List.getElem?_set_self hk] at hc
            cases hc
            cases P with
            | nil => exact absurd (hP.det (.base rfl rfl)) (hxb _ _)
            | cons e' P' =>
                obtain ⟨c', hc', hP'⟩ := Read.cons_iff.mp hP
                cases e' with
                | deref | loan | var | cycle | field | ifThenElse =>
                  simp only [Value.childAt, reduceCtorEq] at hc'
                | bot => ?_
                simp only [Value.childAt, Option.some.injEq] at hc'
                subst hc'
                exact ⟨.field j :: P', Read.cons_iff.mpr ⟨vs[j], by simp [Value.childAt, hk], hP'⟩⟩
          · rw [List.getElem?_set_ne (Ne.symm hjk)] at hc
            exact ⟨.field j :: P, Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, hP⟩⟩
      | _ => simp [Value.childAt] at hc

/-- The wrap keeps the mutable-borrow linkage (its borrows are those of the original value). -/
theorem Value.MutBorrowLinked.wrapFoldedField {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) (τ_b : BC.Ty)
    (h : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).MutBorrowLinked D Δ Γ Ω) :
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ).MutBorrowLinked
      D Δ Γ Ω := by
  intro Q ℓ α₀ α τ_p_0 τ_p v_c hr
  obtain ⟨Q', hr'⟩ := Read.of_wrapFoldedField hk hr (fun _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ _ h => by cases h)
  exact h hr'

/-- The wrap keeps the shared-borrow linkage. -/
theorem Value.SharedBorrowLinked.wrapFoldedField {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) (τ_b : BC.Ty)
    (h : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).SharedBorrowLinked D Δ Γ Ω) :
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ).SharedBorrowLinked
      D Δ Γ Ω := by
  intro Q ℓ α₀ τ₀ α τ hr
  obtain ⟨Q', hr'⟩ := Read.of_wrapFoldedField hk hr (fun _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ _ h => by cases h)
  exact h hr'

/-- The wrap keeps forgettability in every context (bottoms are forgettable,
    Forgettable-Bot; the header is kept): the forgettability side of a subtyping lifted through
    a write (`Value.ForgetKept`'s body, stated without its context hypotheses). -/
theorem Forgettable.wrapFoldedField {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) (τ_b : BC.Ty)
    (h : Forgettable D Δ Γ Α inside (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) :
    Forgettable D Δ Γ Α inside
      (.adt T n false (some (αs, θ₀)) τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ) := by
  cases h with
  | adt hv hT hc hlenτ hn hlenvs hbc hΓh hfs =>
      simp only [Value.adt.injEq] at hv
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv
      refine .adt rfl hT hc hlenτ hn (by simpa using hlenvs) hbc hΓh fun j hj => ?_
      by_cases hjk : j = k
      · subst hjk
        simp only [List.getElem_set_self]
        exact .bot rfl
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        exact hfs j (by simpa using hj)
  | _ => simp_all

end BorrowCheck.LLBCA

end
