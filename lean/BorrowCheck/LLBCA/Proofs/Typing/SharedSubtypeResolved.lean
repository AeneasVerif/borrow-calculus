module

public import BorrowCheck.LLBCA.Proofs.Typing.GuardsKnown
public import BorrowCheck.LLBCA.Proofs.SymbolFactsExtend

/-!
Proof-only resolution transport for LLBCα shared views (S proof migration).

* `SharedSubtypeVT.resolve_target`: a shared view of a value whose physical
  conditionals record known guards is also a view of the resolved target.
* `SharedSubtypeVT.restore_target`: a view of a resolved well-formed target is a
  view of the raw target (Known-Intro rules and the layout-aware field bridge).
* `SharedSubtypeVT.trans_resolved`: composition with a resolved BC step.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

theorem SymbolFacts.resolve_idem (S : SymbolFacts) (τ : BC.Value) :
    S.resolve (S.resolve τ) = S.resolve τ :=
  SymbolFacts.resolve_resolve_of_guard (fun _ _ h => h) τ

theorem ResolvedSharedSubtype.resolve_right {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {S : SymbolFacts} {τ τ' : BC.Value} (h : ResolvedSharedSubtype D Δ Γ S τ τ') :
    ResolvedSharedSubtype D Δ Γ S τ (S.resolve τ') := by
  unfold ResolvedSharedSubtype at h ⊢
  rw [SymbolFacts.resolve_idem]
  exact h

theorem ResolvedSharedSubtype.of_resolve_right {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {S : SymbolFacts} {τ τ' : BC.Value}
    (h : ResolvedSharedSubtype D Δ Γ S τ (S.resolve τ')) :
    ResolvedSharedSubtype D Δ Γ S τ τ' := by
  unfold ResolvedSharedSubtype at h ⊢
  rw [SymbolFacts.resolve_idem] at h
  exact h

/-- Compatibility with a well-formed type is compatibility with its resolution. -/
theorem SymbolFacts.compat_resolve_right {S : SymbolFacts} {Δ : BC.TyVarCtx} {τ τ' : BC.Value}
    (h : BC.Compat D τ τ') (hw : τ'.WellFormed D Δ) : BC.Compat D τ (S.resolve τ') :=
  h.trans (S.compat_resolve hw)

theorem SymbolFacts.compat_of_resolve_right {S : SymbolFacts} {Δ : BC.TyVarCtx} {τ τ' : BC.Value}
    (h : BC.Compat D τ (S.resolve τ')) (hw : τ'.WellFormed D Δ) : BC.Compat D τ τ' :=
  h.trans (S.compat_resolve hw).symm

theorem SymbolFacts.fieldTypes_length_eq (T_d : BC.TypeDecl) (n : Nat)
    (αs αs' : List (Option BC.Lifetime)) (τs τs' : List BC.Value) :
    (T_d.fieldTypes n αs τs).length = (T_d.fieldTypes n αs' τs').length := by
  simp only [BC.TypeDecl.fieldTypes, List.length_map]

theorem SymbolFacts.resolve_substWfOk {D : BC.DeclCtx} (hD : D.WellFormed) (S : SymbolFacts)
    {Δ : BC.TyVarCtx} {T_d : BC.TypeDecl}
    {τs : List BC.Value} (hlen : T_d.typeVars.length = τs.length)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    BC.SubstWfOk D T_d Δ τs (τs.map S.resolve) := by
  refine ⟨hD, hlen, by simpa using hlen, hw, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
    exact S.wellFormed_resolve hD (hw v hv)
  · rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact (S.compat_resolve (hw v hv)).toShape

/-- The layout-aware ADT field bridge, in both directions, as BC shared steps. -/
theorem SymbolFacts.fieldTypes_resolve_shared {D : BC.DeclCtx} (hD : D.WellFormed)
    (S : SymbolFacts) {Δ : BC.TyVarCtx} {T : String}
    {T_d : BC.TypeDecl} {αs : List (Option BC.Lifetime)} {τs : List BC.Value}
    (hd : D.HasTypeDecl T T_d) (hw : (BC.Value.adt T αs τs).WellFormed D Δ)
    {n : Nat} (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length) (Γ : LftCtx) :
    BC.SharedSubtype D Δ Γ (S.resolve (T_d.fieldTypes n αs τs)[k])
        ((T_d.fieldTypes n αs (τs.map S.resolve))[k]'(by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk)) ∧
      BC.SharedSubtype D Δ Γ ((T_d.fieldTypes n αs (τs.map S.resolve))[k]'(by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk))
        (S.resolve (T_d.fieldTypes n αs τs)[k]) := by
  obtain ⟨⟨U_d, hu, hlenα, hlenτ⟩, hargs⟩ := BC.Value.WellFormed.adt_iff.mp hw
  have heq := hd.unique hu
  subst U_d
  have hok := SymbolFacts.resolve_substWfOk hD S hlenτ hargs
  have hfield := BC.TypeDecl.fieldTypes_wellFormed hD hd hw k hk
  have hw' : (BC.Value.adt T αs (τs.map S.resolve)).WellFormed D Δ :=
    BC.Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, hlenα, hok.len'⟩, hok.args'⟩
  have hfield' := BC.TypeDecl.fieldTypes_wellFormed hD hd hw' k
    (by simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk)
  have hrf := S.wellFormed_resolve hD hfield
  obtain ⟨h₁, h₂⟩ := (S.fieldTypes_resolve_layoutEquivalent hok hd hn k hk).subtype
    hD Δ Γ ∅ hrf hfield'
  exact ⟨h₁.toShared hD hrf, h₂.toShared hD hfield'⟩

/-! ### Inversion of resolution at targets without a known head conditional -/

theorem SymbolFacts.resolve_eq_lit {S : SymbolFacts} {τ : BC.Value} {t : BC.Literal.Ty}
    (hN : ∀ s a b, τ = .ifThenElse s a b → S.guard s = none)
    (h : S.resolve τ = .lit t) :
    τ = .lit t := by
  cases τ with
  | lit t₀ =>
      simp only [SymbolFacts.resolve, BC.Value.lit.injEq] at h
      rw [h]
  | ifThenElse s a b =>
      simp only [SymbolFacts.resolve, hN s a b rfl, reduceCtorEq] at h
  | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | bot | symbolic =>
      simp only [SymbolFacts.resolve, reduceCtorEq] at h

theorem SymbolFacts.resolve_eq_var {S : SymbolFacts} {τ : BC.Value} {x : String}
    (hN : ∀ s a b, τ = .ifThenElse s a b → S.guard s = none)
    (h : S.resolve τ = .var x) :
    τ = .var x := by
  cases τ with
  | var x₀ =>
      simp only [SymbolFacts.resolve, BC.Value.var.injEq] at h
      rw [h]
  | ifThenElse s a b =>
      simp only [SymbolFacts.resolve, hN s a b rfl, reduceCtorEq] at h
  | lit | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | bot | symbolic =>
      simp only [SymbolFacts.resolve, reduceCtorEq] at h

theorem SymbolFacts.resolve_eq_bot {S : SymbolFacts} {τ : BC.Value} {t : BC.Value}
    (hN : ∀ s a b, τ = .ifThenElse s a b → S.guard s = none)
    (h : S.resolve τ = .bot t) :
    τ = .bot t := by
  cases τ with
  | bot t₀ =>
      simp only [SymbolFacts.resolve, BC.Value.bot.injEq] at h
      rw [h]
  | ifThenElse s a b =>
      simp only [SymbolFacts.resolve, hN s a b rfl, reduceCtorEq] at h
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | symbolic =>
      simp only [SymbolFacts.resolve, reduceCtorEq] at h

theorem SymbolFacts.resolve_eq_symbolic {S : SymbolFacts} {τ : BC.Value} {x : BC.SymbolId} {t : BC.Literal.Ty}
    (hN : ∀ s a b, τ = .ifThenElse s a b → S.guard s = none)
    (h : S.resolve τ = .symbolic x t) :
    τ = .symbolic x t := by
  cases τ with
  | symbolic x₀ t₀ =>
      simp only [SymbolFacts.resolve, BC.Value.symbolic.injEq] at h
      rw [h.1, h.2]
  | ifThenElse s a b =>
      simp only [SymbolFacts.resolve, hN s a b rfl, reduceCtorEq] at h
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | bot =>
      simp only [SymbolFacts.resolve, reduceCtorEq] at h

theorem SymbolFacts.resolve_eq_mutBorrow {S : SymbolFacts} {τ : BC.Value} {α : Option BC.Lifetime} {p c : BC.Value}
    (hN : ∀ s a b, τ = .ifThenElse s a b → S.guard s = none)
    (h : S.resolve τ = .mutBorrow α p c) :
    ∃ p' c', τ = .mutBorrow α p' c' ∧ S.resolve p' = p ∧ S.resolve c' = c := by
  cases τ with
  | mutBorrow α₀ p₀ c₀ =>
      simp only [SymbolFacts.resolve, BC.Value.mutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨p₀, c₀, rfl, rfl, rfl⟩
  | ifThenElse s a b =>
      simp only [SymbolFacts.resolve, hN s a b rfl, reduceCtorEq] at h
  | lit | var | tuple | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | bot | symbolic =>
      simp only [SymbolFacts.resolve, reduceCtorEq] at h

theorem SymbolFacts.resolve_eq_shrBorrow {S : SymbolFacts} {τ : BC.Value} {α : Option BC.Lifetime} {x : BC.Value}
    (hN : ∀ s a b, τ = .ifThenElse s a b → S.guard s = none)
    (h : S.resolve τ = .shrBorrow α x) :
    ∃ x', τ = .shrBorrow α x' ∧ S.resolve x' = x := by
  cases τ with
  | shrBorrow α₀ x₀ =>
      simp only [SymbolFacts.resolve, BC.Value.shrBorrow.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨x₀, rfl, rfl⟩
  | ifThenElse s a b =>
      simp only [SymbolFacts.resolve, hN s a b rfl, reduceCtorEq] at h
  | lit | var | tuple | mutBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | bot | symbolic =>
      simp only [SymbolFacts.resolve, reduceCtorEq] at h

theorem SymbolFacts.resolve_eq_mutLoan {S : SymbolFacts} {τ : BC.Value} {α : Option BC.Lifetime} {x : BC.Value}
    (hN : ∀ s a b, τ = .ifThenElse s a b → S.guard s = none)
    (h : S.resolve τ = .mutLoan α x) :
    ∃ x', τ = .mutLoan α x' ∧ S.resolve x' = x := by
  cases τ with
  | mutLoan α₀ x₀ =>
      simp only [SymbolFacts.resolve, BC.Value.mutLoan.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨x₀, rfl, rfl⟩
  | ifThenElse s a b =>
      simp only [SymbolFacts.resolve, hN s a b rfl, reduceCtorEq] at h
  | lit | var | tuple | mutBorrow | shrBorrow | shrLoan | resBorrow | resLoan | box | adt | cons | bot | symbolic =>
      simp only [SymbolFacts.resolve, reduceCtorEq] at h

theorem SymbolFacts.resolve_eq_shrLoan {S : SymbolFacts} {τ : BC.Value} {α : Option BC.Lifetime} {x : BC.Value}
    (hN : ∀ s a b, τ = .ifThenElse s a b → S.guard s = none)
    (h : S.resolve τ = .shrLoan α x) :
    ∃ x', τ = .shrLoan α x' ∧ S.resolve x' = x := by
  cases τ with
  | shrLoan α₀ x₀ =>
      simp only [SymbolFacts.resolve, BC.Value.shrLoan.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨x₀, rfl, rfl⟩
  | ifThenElse s a b =>
      simp only [SymbolFacts.resolve, hN s a b rfl, reduceCtorEq] at h
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | resBorrow | resLoan | box | adt | cons | bot | symbolic =>
      simp only [SymbolFacts.resolve, reduceCtorEq] at h

theorem SymbolFacts.resolve_eq_box {S : SymbolFacts} {τ : BC.Value} {x : BC.Value}
    (hN : ∀ s a b, τ = .ifThenElse s a b → S.guard s = none)
    (h : S.resolve τ = .box x) :
    ∃ x', τ = .box x' ∧ S.resolve x' = x := by
  cases τ with
  | box x₀ =>
      simp only [SymbolFacts.resolve, BC.Value.box.injEq] at h
      obtain rfl := h
      exact ⟨x₀, rfl, rfl⟩
  | ifThenElse s a b =>
      simp only [SymbolFacts.resolve, hN s a b rfl, reduceCtorEq] at h
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | adt | cons | bot | symbolic =>
      simp only [SymbolFacts.resolve, reduceCtorEq] at h

theorem SymbolFacts.resolve_eq_resBorrow {S : SymbolFacts} {τ : BC.Value} {α β : Option BC.Lifetime} {p f : BC.Value}
    (hN : ∀ s a b, τ = .ifThenElse s a b → S.guard s = none)
    (h : S.resolve τ = .resBorrow α p β f) :
    ∃ p' f', τ = .resBorrow α p' β f' ∧ S.resolve p' = p ∧ S.resolve f' = f := by
  cases τ with
  | resBorrow α₀ p₀ β₀ f₀ =>
      simp only [SymbolFacts.resolve, BC.Value.resBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨p₀, f₀, rfl, rfl, rfl⟩
  | ifThenElse s a b =>
      simp only [SymbolFacts.resolve, hN s a b rfl, reduceCtorEq] at h
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resLoan | box | adt | cons | bot | symbolic =>
      simp only [SymbolFacts.resolve, reduceCtorEq] at h

theorem SymbolFacts.resolve_eq_resLoan {S : SymbolFacts} {τ : BC.Value} {α β : Option BC.Lifetime} {p c f : BC.Value}
    (hN : ∀ s a b, τ = .ifThenElse s a b → S.guard s = none)
    (h : S.resolve τ = .resLoan α p c β f) :
    ∃ p' c' f', τ = .resLoan α p' c' β f' ∧ S.resolve p' = p ∧ S.resolve c' = c ∧
      S.resolve f' = f := by
  cases τ with
  | resLoan α₀ p₀ c₀ β₀ f₀ =>
      simp only [SymbolFacts.resolve, BC.Value.resLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨p₀, c₀, f₀, rfl, rfl, rfl, rfl⟩
  | ifThenElse s a b =>
      simp only [SymbolFacts.resolve, hN s a b rfl, reduceCtorEq] at h
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | box | adt | cons | bot | symbolic =>
      simp only [SymbolFacts.resolve, reduceCtorEq] at h

theorem SymbolFacts.resolve_eq_tuple {S : SymbolFacts} {τ : BC.Value} {τs : List BC.Value}
    (hN : ∀ s a b, τ = .ifThenElse s a b → S.guard s = none)
    (h : S.resolve τ = .tuple τs) :
    ∃ τs', τ = .tuple τs' ∧ τs'.map S.resolve = τs := by
  cases τ with
  | tuple τs₀ =>
      simp only [SymbolFacts.resolve, BC.Value.tuple.injEq] at h
      obtain rfl := h
      exact ⟨τs₀, rfl, rfl⟩
  | ifThenElse s a b =>
      simp only [SymbolFacts.resolve, hN s a b rfl, reduceCtorEq] at h
  | lit | var | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | bot | symbolic =>
      simp only [SymbolFacts.resolve, reduceCtorEq] at h

theorem SymbolFacts.resolve_eq_adt {S : SymbolFacts} {τ : BC.Value} {T : String} {αs : List (Option BC.Lifetime)} {τs : List BC.Value}
    (hN : ∀ s a b, τ = .ifThenElse s a b → S.guard s = none)
    (h : S.resolve τ = .adt T αs τs) :
    ∃ τs', τ = .adt T αs τs' ∧ τs'.map S.resolve = τs := by
  cases τ with
  | adt T₀ αs₀ τs₀ =>
      simp only [SymbolFacts.resolve, BC.Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨τs₀, rfl, rfl⟩
  | ifThenElse s a b =>
      simp only [SymbolFacts.resolve, hN s a b rfl, reduceCtorEq] at h
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | cons | bot | symbolic =>
      simp only [SymbolFacts.resolve, reduceCtorEq] at h

theorem SymbolFacts.resolve_eq_cons {S : SymbolFacts} {τ : BC.Value} {T : String} {n : Nat} {τs μs : List BC.Value}
    (hN : ∀ s a b, τ = .ifThenElse s a b → S.guard s = none)
    (h : S.resolve τ = .cons T n τs μs) :
    ∃ μs', τ = .cons T n τs μs' ∧ μs'.map S.resolve = μs := by
  cases τ with
  | cons T₀ n₀ τs₀ μs₀ =>
      simp only [SymbolFacts.resolve, BC.Value.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨μs₀, rfl, rfl⟩
  | ifThenElse s a b =>
      simp only [SymbolFacts.resolve, hN s a b rfl, reduceCtorEq] at h
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | bot | symbolic =>
      simp only [SymbolFacts.resolve, reduceCtorEq] at h

theorem SymbolFacts.resolve_eq_ifThenElse {S : SymbolFacts} {τ : BC.Value}
    {x : BC.SymbolId} {a b : BC.Value}
    (hN : ∀ s a b, τ = .ifThenElse s a b → S.guard s = none)
    (h : S.resolve τ = .ifThenElse x a b) :
    ∃ a' b', τ = .ifThenElse x a' b' ∧ S.guard x = none ∧ S.resolve a' = a ∧
      S.resolve b' = b := by
  cases τ with
  | ifThenElse s a₀ b₀ =>
      have hs := hN s a₀ b₀ rfl
      simp only [SymbolFacts.resolve, hs, BC.Value.ifThenElse.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨a₀, b₀, rfl, hs, rfl, rfl⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | bot | symbolic =>
      simp only [SymbolFacts.resolve, reduceCtorEq] at h

/-- Known head conditionals of a well-formed target are introduced by the
    Known-Intro rules: it suffices to build views of targets whose head is not a
    conditional with a known guard. -/
theorem SharedSubtypeVT.peel_known {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts} {v : Value}
    {X : BC.Value}
    (hcore : ∀ τ', (∀ s a b, τ' = .ifThenElse s a b → S.guard s = none) →
      τ'.WellFormed D Δ.toBC → S.resolve τ' = X → SharedSubtypeVT D Δ Γ S v τ')
    (τ' : BC.Value) (hw : τ'.WellFormed D Δ.toBC) (hX : S.resolve τ' = X) :
    SharedSubtypeVT D Δ Γ S v τ' := by
  by_cases hN : ∀ s a b, τ' = .ifThenElse s a b → S.guard s = none
  · exact hcore τ' hN hw hX
  · simp only [not_forall] at hN
    obtain ⟨s, a, b, hτ, hs⟩ := hN
    have hlta : sizeOf a < sizeOf τ' := by
      simp only [hτ, BC.Value.ifThenElse.sizeOf_spec]
      omega
    have hltb : sizeOf b < sizeOf τ' := by
      simp only [hτ, BC.Value.ifThenElse.sizeOf_spec]
      omega
    subst hτ
    obtain ⟨hc, hwa, hwb⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hw
    cases hg : S.guard s with
    | none => exact absurd hg hs
    | some bv =>
        cases bv with
        | true =>
            simp only [SymbolFacts.resolve, hg] at hX
            exact .ifThenElseKnownIntroTrue rfl hg (peel_known hcore a hwa hX) hc hwb
        | false =>
            simp only [SymbolFacts.resolve, hg] at hX
            exact .ifThenElseKnownIntroFalse rfl hg (peel_known hcore b hwb hX) hc hwa
termination_by sizeOf τ'
decreasing_by
  all_goals assumption

/-- **Forward resolution.** A shared view of a value whose physical
    conditionals all record their selected branch in `S` is also a shared view
    of the resolved target. -/
theorem SharedSubtypeVT.resolve_target {Δ : TyVarCtx} {Γ Γwf : LftCtx} {S : SymbolFacts}
    {Αwf : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf S Αwf allowDead)
    (hg : Value.GuardsKnown S v)
    (h : SharedSubtypeVT D Δ Γ S v τ) :
    SharedSubtypeVT D Δ Γ S v (S.resolve τ) := by
  have hW := h.wellFormed hD hwf
  revert hwf hg hW
  induction h generalizing Γwf Αwf allowDead with
  | lit hv ht hs =>
      intro hwf hg hW
      subst ht
      simp only [SymbolFacts.resolve]
      exact .lit hv rfl hs
  | var hv ht hc =>
      intro hwf hg hW
      subst ht
      simp only [SymbolFacts.resolve]
      exact .var hv rfl hc
  | mutBorrow hv ht hα hc hi ih =>
      intro hwf hg hW
      subst hv ht
      simp only [SymbolFacts.resolve]
      obtain ⟨-, hWp, hWc⟩ := BC.Value.WellFormed.mutBorrow_iff.mp hW
      exact .mutBorrow rfl rfl hα (SymbolFacts.compat_resolve_right hc hWp)
        (ih hwf.2.2.1 (hg.child (e := .deref) rfl) hWc)
  | @cyclicMutBorrow Γ S v τ ℓ α β τ_p τ_c τ'_p τ'_c v_c hv ht hα hc hs hw =>
      intro hwf hg hW
      subst hv ht
      simp only [SymbolFacts.resolve]
      obtain ⟨-, hWp, -⟩ := BC.Value.WellFormed.mutBorrow_iff.mp hW
      exact .cyclicMutBorrow rfl rfl hα (SymbolFacts.compat_resolve_right hc hWp) hs.resolve_right
        (by simpa only [SymbolFacts.resolve] using SymbolFacts.wellFormed_resolve hD S hw)
  | @deadMutBorrow Γ S v τ α β τ_p τ'_p τ_c τ'_c v_inner hv ht hα hc hs hw =>
      intro hwf hg hW
      subst hv ht
      simp only [SymbolFacts.resolve]
      obtain ⟨-, hWp, -⟩ := BC.Value.WellFormed.mutBorrow_iff.mp hW
      exact .deadMutBorrow rfl rfl hα (SymbolFacts.compat_resolve_right hc hWp) hs.resolve_right
        (by simpa only [SymbolFacts.resolve] using SymbolFacts.wellFormed_resolve hD S hw)
  | deadMutBorrowSkip hv hi ih =>
      intro hwf hg hW
      subst hv
      exact .deadMutBorrowSkip rfl (ih hwf.2.2.2.2.1 (hg.child (e := .bot) rfl) hW)
  | @shrBorrow Γ S v τ ℓ P α₀ τ₀ α β τ_b τ' hv ht hα hs hw =>
      intro hwf hg hW
      subst hv ht
      simp only [SymbolFacts.resolve]
      exact .shrBorrow rfl rfl hα hs.resolve_right (by simpa only [SymbolFacts.resolve] using SymbolFacts.wellFormed_resolve hD S hw)
  | @deadShrBorrow Γ S v τ α β τ_b τ' v_inner hv ht hα hs hw =>
      intro hwf hg hW
      subst hv ht
      simp only [SymbolFacts.resolve]
      exact .deadShrBorrow rfl rfl hα hs.resolve_right (by simpa only [SymbolFacts.resolve] using SymbolFacts.wellFormed_resolve hD S hw)
  | deadShrBorrowSkip hv hi ih =>
      intro hwf hg hW
      subst hv
      exact .deadShrBorrowSkip rfl (ih hwf.2.2.2.1 (hg.child (e := .bot) rfl) hW)
  | mutLoan hv hα hm hs hw =>
      intro hwf hg hW
      exact .mutLoan hv hα hm hs.resolve_right (SymbolFacts.wellFormed_resolve hD _ hw)
  | virtualMutLoan hv hα hm hs hw =>
      intro hwf hg hW
      exact .virtualMutLoan hv hα hm hs.resolve_right (SymbolFacts.wellFormed_resolve hD _ hw)
  | cyclicMutLoan hv hm hs hw =>
      intro hwf hg hW
      exact .cyclicMutLoan hv hm hs.resolve_right (SymbolFacts.wellFormed_resolve hD _ hw)
  | fakeMutLoan hv ht hα hi ih =>
      intro hwf hg hW
      subst hv ht
      simp only [SymbolFacts.resolve]
      exact .fakeMutLoan rfl rfl hα
        (ih hwf (hg.child (e := .loan) rfl) (BC.Value.WellFormed.mutLoan_iff.mp hW))
  | virtualMutLoanSkip hv hi ih =>
      intro hwf hg hW
      subst hv
      exact .virtualMutLoanSkip rfl (ih hwf.1 (hg.child (e := .loan) rfl) hW)
  | fakeMutLoanSkip hv hi ih =>
      intro hwf hg hW
      subst hv
      exact .fakeMutLoanSkip rfl (ih hwf (hg.child (e := .loan) rfl) hW)
  | shrLoan hv ht hi ih =>
      intro hwf hg hW
      subst hv ht
      simp only [SymbolFacts.resolve]
      exact .shrLoan rfl rfl
        (ih hwf.2 (hg.child (e := .loan) rfl) (BC.Value.WellFormed.shrLoan_iff.mp hW))
  | resBorrow hv hα hβ hm hc hs hw =>
      intro hwf hg hW
      exact .resBorrow hv hα hβ hm hc hs.resolve_right (SymbolFacts.wellFormed_resolve hD _ hw)
  | @cyclicResBorrow Γ S v τ τ_f τ'_f τ_p τ'_c τ_view τs ℓ β₀ β β' hv ht hβ hm hc hs hw =>
      intro hwf hg hW
      subst hv ht
      simp only [SymbolFacts.resolve]
      obtain ⟨-, hWf, -⟩ := BC.Value.WellFormed.mutBorrow_iff.mp hW
      exact .cyclicResBorrow rfl rfl hβ hm (SymbolFacts.compat_resolve_right hc hWf) hs.resolve_right
        (by simpa only [SymbolFacts.resolve] using SymbolFacts.wellFormed_resolve hD S hw)
  | activatedResBorrow hv ht hi ih =>
      intro hwf hg hW
      subst hv ht
      simp only [SymbolFacts.resolve]
      obtain ⟨hc, hWp, hWf⟩ := BC.Value.WellFormed.resBorrow_iff.mp hW
      exact .activatedResBorrow rfl rfl (by simpa only [SymbolFacts.resolve] using (
        ih hwf.2.1 (hg.child (e := .loan) rfl)
          (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hc.symm, hWf, hWp⟩)))
  | activatedResBorrowSkip hv hi ih =>
      intro hwf hg hW
      subst hv
      exact .activatedResBorrowSkip rfl (ih hwf.2.1 (hg.child (e := .loan) rfl) hW)
  | resBorrowDeadRight ht hi ih =>
      intro hwf hg hW
      subst ht
      simp only [SymbolFacts.resolve]
      obtain ⟨hc, hWp, hWf⟩ := BC.Value.WellFormed.resBorrow_iff.mp hW
      exact .resBorrowDeadRight rfl (by simpa only [SymbolFacts.resolve] using (
        ih hwf hg (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hc.symm, hWf, hWp⟩)))
  | resLoan hv hα hβ hc hi hm hs hw =>
      intro hwf hg hW
      exact .resLoan hv hα hβ hc hi hm hs.resolve_right (SymbolFacts.wellFormed_resolve hD _ hw)
  | cyclicResLoan hv hβ hm hs hw =>
      intro hwf hg hW
      exact .cyclicResLoan hv hβ hm hs.resolve_right (SymbolFacts.wellFormed_resolve hD _ hw)
  | @activatedResLoan Γ S v v_l τ τ_p τ'_p τ_c τ'_c τ_f τ'_f α α' β β' hv ht hd hc hs hw hi ih =>
      intro hwf hg hW
      subst hv ht
      simp only [SymbolFacts.resolve]
      obtain ⟨-, -, hWp, -, hWf⟩ := BC.Value.WellFormed.resLoan_iff.mp hW
      exact .activatedResLoan rfl rfl hd (SymbolFacts.compat_resolve_right hc hWp) hs.resolve_right
        (by simpa only [SymbolFacts.resolve] using SymbolFacts.wellFormed_resolve hD S hw)
        (by simpa only [SymbolFacts.resolve] using (
          ih hwf.2.2.1 (hg.child (e := .loan) rfl) (BC.Value.WellFormed.mutLoan_iff.mpr hWf)))
  | activatedResLoanSkip hv hi ih =>
      intro hwf hg hW
      subst hv
      exact .activatedResLoanSkip rfl (ih hwf.2.2.1 (hg.child (e := .loan) rfl) hW)
  | resLoanDeadRight ht hd hpc hcf hi ih =>
      intro hwf hg hW
      subst ht
      simp only [SymbolFacts.resolve]
      obtain ⟨-, -, hWp, hWc, hWf⟩ := BC.Value.WellFormed.resLoan_iff.mp hW
      exact .resLoanDeadRight rfl hd (SymbolFacts.compat_resolve_both _ hWp hWc hpc)
        (SymbolFacts.compat_resolve_both _ hWc hWf hcf)
        (by simpa only [SymbolFacts.resolve] using (
          ih hwf hg (BC.Value.WellFormed.mutLoan_iff.mpr hWf)))
  | box hv ht hi ih =>
      intro hwf hg hW
      subst hv ht
      simp only [SymbolFacts.resolve]
      exact .box rfl rfl
        (ih hwf (hg.child (e := .deref) rfl) (BC.Value.WellFormed.box_iff.mp hW))
  | tuple hv ht hlen hc ih =>
      intro hwf hg hW
      subst hv ht
      simp only [SymbolFacts.resolve]
      have hWs := BC.Value.WellFormed.tuple_iff.mp hW
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simp only [List.getElem_map]
      exact ih i hi (Values.WellFormed.get hwf i hi)
        (hg.child (e := .field i) (by simp only [Value.childAt, List.getElem?_eq_getElem hi]))
        (hWs _ (List.getElem_mem _))
  | botBot hv ht hc =>
      intro hwf hg hW
      subst ht
      simp only [SymbolFacts.resolve]
      exact .botBot hv rfl hc
  | botEnter hv hi ih =>
      intro hwf hg hW
      subst hv
      exact .botEnter rfl (ih hwf.2.2.1 (hg.child (e := .bot) rfl) hW)
  | bot ht hc =>
      intro hwf hg hW
      subst ht
      simp only [SymbolFacts.resolve]
      exact .bot rfl hc
  | shrLoanLeft hv hi ih =>
      intro hwf hg hW
      subst hv
      exact .shrLoanLeft rfl (ih hwf.2 (hg.child (e := .loan) rfl) hW)
  | mutLoanRight ht hi ih =>
      intro hwf hg hW
      subst ht
      simp only [SymbolFacts.resolve]
      exact .mutLoanRight rfl (ih hwf hg (BC.Value.WellFormed.mutLoan_iff.mp hW))
  | shrLoanRight ht hi ih =>
      intro hwf hg hW
      subst ht
      simp only [SymbolFacts.resolve]
      exact .shrLoanRight rfl (ih hwf hg (BC.Value.WellFormed.shrLoan_iff.mp hW))
  | @mutBorrowDeadRight Γ S v τ α τ_p τ_c ht hd hc =>
      intro hwf hg hW
      subst ht
      have hc' := hc.compat (SymbolFacts.compat_resolve S hW)
      simp only [SymbolFacts.resolve] at hc' ⊢
      exact .mutBorrowDeadRight rfl hd hc'
  | @shrBorrowDeadRight Γ S v τ α τ_b ht hd hc =>
      intro hwf hg hW
      subst ht
      have hc' := hc.compat (SymbolFacts.compat_resolve S hW)
      simp only [SymbolFacts.resolve] at hc' ⊢
      exact .shrBorrowDeadRight rfl hd hc'
  | adt hv ht hd hlenα hlenτ hc hn hf hlen hfields ih =>
      intro hwf hg hW
      subst hv ht hf
      simp only [SymbolFacts.resolve]
      have hargs := (BC.Value.WellFormed.adt_iff.mp hW).2
      refine .adt rfl rfl hd hlenα (by simpa only [List.length_map] using hlenτ) ?_ hn rfl
        (by rw [hlen]; exact SymbolFacts.fieldTypes_length_eq _ _ _ _ _ _) ?_
      · intro j hj
        simp only [List.getElem_map]
        exact SymbolFacts.compat_resolve_right (hc j hj) (hargs _ (List.getElem_mem _))
      · intro k hk hk'
        have hk₀ := hlen ▸ hk
        have hwk := Values.WellFormed.get hwf.2.1 k hk
        have hres := ih k hk hk₀ hwk
          (hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk]))
          (BC.TypeDecl.fieldTypes_wellFormed hD hd hW k hk₀)
        exact hres.trans hD hwk (SymbolFacts.fieldTypes_resolve_shared hD _ hd hW hn k hk₀ _).1
  | cons hv ht hlenτ hc hlen hfields ih =>
      intro hwf hg hW
      subst hv ht
      simp only [SymbolFacts.resolve]
      have hWμ := (BC.Value.WellFormed.cons_iff.mp hW).2.2
      refine .cons rfl rfl hlenτ hc (by simpa only [List.length_map] using hlen) ?_
      intro k hk
      simp only [List.getElem_map]
      exact ih k hk (Values.WellFormed.get hwf.2.1 k hk)
        (hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk]))
        (hWμ _ (List.getElem_mem _))
  | symbolicElim hv ht hi ih =>
      intro hwf hg hW
      subst ht
      simp only [SymbolFacts.resolve]
      exact .symbolicElim hv rfl hi
  | symbolicSubtype hv ht hi ih =>
      intro hwf hg hW
      subst ht
      simp only [SymbolFacts.resolve]
      exact .symbolicSubtype hv rfl hi
  | ifThenElseTrue hv ht hi hs hw ih =>
      intro hwf hg hW
      subst hv ht
      simp only [SymbolFacts.resolve]
      have hguard := hg.head
      obtain ⟨-, hW₀, -⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hW
      simp only [hguard]
      exact .ifThenElseKnownElim rfl hguard
        (ih hwf.1 (hg.child (e := .ifThenElse) rfl) hW₀)
  | ifThenElseFalse hv ht hs hi hw ih =>
      intro hwf hg hW
      subst hv ht
      simp only [SymbolFacts.resolve]
      have hguard := hg.head
      obtain ⟨-, -, hW₁⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hW
      simp only [hguard]
      exact .ifThenElseKnownElim rfl hguard
        (ih hwf.1 (hg.child (e := .ifThenElse) rfl) hW₁)
  | ifThenElseElim hv hi hs ih =>
      intro hwf hg hW
      subst hv
      exact .ifThenElseElim rfl (ih hwf.1 (hg.child (e := .ifThenElse) rfl) hW)
        hs.resolve_right
  | ifThenElseKnownElim hv hguard hi ih =>
      intro hwf hg hW
      subst hv
      exact .ifThenElseKnownElim rfl hguard (ih hwf.1 (hg.child (e := .ifThenElse) rfl) hW)
  | ifThenElseKnownIntroTrue ht hguard hi hc hw ih =>
      intro hwf hg hW
      subst ht
      simp only [SymbolFacts.resolve]
      obtain ⟨-, hW₀, -⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hW
      simp only [hguard]
      exact ih hwf hg hW₀
  | ifThenElseKnownIntroFalse ht hguard hi hc hw ih =>
      intro hwf hg hW
      subst ht
      simp only [SymbolFacts.resolve]
      obtain ⟨-, -, hW₁⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hW
      simp only [hguard]
      exact ih hwf hg hW₁

/-- **Backward resolution** (bounded form). A shared view of the resolution of
    a well-formed target is a view of the target itself: known conditionals are
    re-introduced by the Known-Intro rules, compatibility and resolved premises
    are read back through `compat_resolve`/idempotence, and ADT fields cross the
    layout-aware field bridge by raw `SharedSubtypeVT.trans`. The bound on the
    value size drives the recursion through that bridge. -/
theorem SharedSubtypeVT.restore_target_lt {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ (N : Nat) {Γ Γwf : LftCtx} {S : SymbolFacts} {Αwf : BC.LftSet} {allowDead : Bool}
      {v : Value} {X : BC.Value},
      SharedSubtypeVT D Δ Γ S v X → sizeOf v < N →
      v.WellFormed D Δ Γwf S Αwf allowDead →
      ∀ τ', τ'.WellFormed D Δ.toBC → S.resolve τ' = X → SharedSubtypeVT D Δ Γ S v τ'
  | 0, _, _, _, _, _, _, _, _ => fun hlt => absurd hlt (Nat.not_lt_zero _)
  | N + 1, _, Γwf, _, Αwf, allowDead, _, _, h => by
    induction h generalizing Γwf Αwf allowDead with
    | lit hv ht hs =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        rw [SymbolFacts.resolve_eq_lit hN hX]
        exact .lit hv rfl hs
    | var hv ht hc =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        rw [SymbolFacts.resolve_eq_var hN hX]
        exact .var hv rfl hc
    | mutBorrow hv ht hα hc hi ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst hv ht
        obtain ⟨p', c', rfl, rfl, rfl⟩ := SymbolFacts.resolve_eq_mutBorrow hN hX
        obtain ⟨-, hWp, hWc⟩ := BC.Value.WellFormed.mutBorrow_iff.mp hW
        exact .mutBorrow rfl rfl hα (SymbolFacts.compat_of_resolve_right hc hWp)
          (ih _ _ _ (by simp only [Value.mutBorrow.sizeOf_spec] at hlt; omega) hwf.2.2.1 c' hWc rfl)
    | cyclicMutBorrow hv ht hα hc hs hw =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        obtain ⟨p', c', rfl, rfl, rfl⟩ := SymbolFacts.resolve_eq_mutBorrow hN hX
        obtain ⟨-, hWp, -⟩ := BC.Value.WellFormed.mutBorrow_iff.mp hW
        exact .cyclicMutBorrow hv rfl hα (SymbolFacts.compat_of_resolve_right hc hWp)
          hs.of_resolve_right hW
    | deadMutBorrow hv ht hα hc hs hw =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        obtain ⟨p', c', rfl, rfl, rfl⟩ := SymbolFacts.resolve_eq_mutBorrow hN hX
        obtain ⟨-, hWp, -⟩ := BC.Value.WellFormed.mutBorrow_iff.mp hW
        exact .deadMutBorrow hv rfl hα (SymbolFacts.compat_of_resolve_right hc hWp)
          hs.of_resolve_right hW
    | deadMutBorrowSkip hv hi ih =>
        intro hlt hwf τ' hW hX
        subst hv
        exact .deadMutBorrowSkip rfl
          (ih _ _ _ (by simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hlt; omega) hwf.2.2.2.2.1 τ' hW hX)
    | shrBorrow hv ht hα hs hw =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        obtain ⟨b', rfl, rfl⟩ := SymbolFacts.resolve_eq_shrBorrow hN hX
        exact .shrBorrow hv rfl hα hs.of_resolve_right hW
    | deadShrBorrow hv ht hα hs hw =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        obtain ⟨b', rfl, rfl⟩ := SymbolFacts.resolve_eq_shrBorrow hN hX
        exact .deadShrBorrow hv rfl hα hs.of_resolve_right hW
    | deadShrBorrowSkip hv hi ih =>
        intro hlt hwf τ' hW hX
        subst hv
        exact .deadShrBorrowSkip rfl
          (ih _ _ _ (by simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hlt; omega) hwf.2.2.2.1 τ' hW hX)
    | mutLoan hv hα hm hs hw =>
        intro hlt hwf τ' hW hX
        subst hX
        exact .mutLoan hv hα hm hs.of_resolve_right hW
    | virtualMutLoan hv hα hm hs hw =>
        intro hlt hwf τ' hW hX
        subst hX
        exact .virtualMutLoan hv hα hm hs.of_resolve_right hW
    | cyclicMutLoan hv hm hs hw =>
        intro hlt hwf τ' hW hX
        subst hX
        exact .cyclicMutLoan hv hm hs.of_resolve_right hW
    | fakeMutLoan hv ht hα hi ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst hv ht
        obtain ⟨x', rfl, rfl⟩ := SymbolFacts.resolve_eq_mutLoan hN hX
        exact .fakeMutLoan rfl rfl hα
          (ih _ _ _ (by simp only [Value.fakeMutLoan.sizeOf_spec] at hlt; omega) hwf x' (BC.Value.WellFormed.mutLoan_iff.mp hW) rfl)
    | virtualMutLoanSkip hv hi ih =>
        intro hlt hwf τ' hW hX
        subst hv
        exact .virtualMutLoanSkip rfl
          (ih _ _ _ (by simp only [Value.virtualMutLoan.sizeOf_spec] at hlt; omega) hwf.1 τ' hW hX)
    | fakeMutLoanSkip hv hi ih =>
        intro hlt hwf τ' hW hX
        subst hv
        exact .fakeMutLoanSkip rfl (ih _ _ _ (by simp only [Value.fakeMutLoan.sizeOf_spec] at hlt; omega) hwf τ' hW hX)
    | shrLoan hv ht hi ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst hv ht
        obtain ⟨x', rfl, rfl⟩ := SymbolFacts.resolve_eq_shrLoan hN hX
        exact .shrLoan rfl rfl
          (ih _ _ _ (by simp only [Value.shrLoan.sizeOf_spec] at hlt; omega) hwf.2 x' (BC.Value.WellFormed.shrLoan_iff.mp hW) rfl)
    | resBorrow hv hα hβ hm hc hs hw =>
        intro hlt hwf τ' hW hX
        subst hX
        exact .resBorrow hv hα hβ hm hc hs.of_resolve_right hW
    | cyclicResBorrow hv ht hβ hm hc hs hw =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        obtain ⟨f', c', rfl, rfl, rfl⟩ := SymbolFacts.resolve_eq_mutBorrow hN hX
        obtain ⟨-, hWf, -⟩ := BC.Value.WellFormed.mutBorrow_iff.mp hW
        exact .cyclicResBorrow hv rfl hβ hm (SymbolFacts.compat_of_resolve_right hc hWf)
          hs.of_resolve_right hW
    | activatedResBorrow hv ht hi ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst hv ht
        obtain ⟨p', f', rfl, rfl, rfl⟩ := SymbolFacts.resolve_eq_resBorrow hN hX
        obtain ⟨hc, hWp, hWf⟩ := BC.Value.WellFormed.resBorrow_iff.mp hW
        exact .activatedResBorrow rfl rfl
          (ih _ _ _ (by simp only [Value.activatedResBorrow.sizeOf_spec] at hlt; omega) hwf.2.1 (.mutBorrow _ f' p')
            (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hc.symm, hWf, hWp⟩)
            (by simp only [SymbolFacts.resolve]))
    | activatedResBorrowSkip hv hi ih =>
        intro hlt hwf τ' hW hX
        subst hv
        exact .activatedResBorrowSkip rfl
          (ih _ _ _ (by simp only [Value.activatedResBorrow.sizeOf_spec] at hlt; omega) hwf.2.1 τ' hW hX)
    | resBorrowDeadRight ht hi ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        obtain ⟨p', f', rfl, rfl, rfl⟩ := SymbolFacts.resolve_eq_resBorrow hN hX
        obtain ⟨hc, hWp, hWf⟩ := BC.Value.WellFormed.resBorrow_iff.mp hW
        exact .resBorrowDeadRight rfl
          (ih _ _ _ hlt hwf (.mutBorrow _ f' p')
            (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hc.symm, hWf, hWp⟩)
            (by simp only [SymbolFacts.resolve]))
    | resLoan hv hα hβ hc hi hm hs hw =>
        intro hlt hwf τ' hW hX
        subst hX
        exact .resLoan hv hα hβ hc hi hm hs.of_resolve_right hW
    | cyclicResLoan hv hβ hm hs hw =>
        intro hlt hwf τ' hW hX
        subst hX
        exact .cyclicResLoan hv hβ hm hs.of_resolve_right hW
    | activatedResLoan hv ht hd hc hs hw hi ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst hv ht
        obtain ⟨p', c', f', rfl, rfl, rfl, rfl⟩ := SymbolFacts.resolve_eq_resLoan hN hX
        obtain ⟨-, -, hWp, -, hWf⟩ := BC.Value.WellFormed.resLoan_iff.mp hW
        exact .activatedResLoan rfl rfl hd (SymbolFacts.compat_of_resolve_right hc hWp)
          hs.of_resolve_right hW
          (ih _ _ _ (by simp only [Value.activatedResLoan.sizeOf_spec] at hlt; omega) hwf.2.2.1 (.mutLoan _ f')
            (BC.Value.WellFormed.mutLoan_iff.mpr hWf) (by simp only [SymbolFacts.resolve]))
    | activatedResLoanSkip hv hi ih =>
        intro hlt hwf τ' hW hX
        subst hv
        exact .activatedResLoanSkip rfl
          (ih _ _ _ (by simp only [Value.activatedResLoan.sizeOf_spec] at hlt; omega) hwf.2.2.1 τ' hW hX)
    | resLoanDeadRight ht hd hpc hcf hi ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        obtain ⟨p', c', f', rfl, rfl, rfl, rfl⟩ := SymbolFacts.resolve_eq_resLoan hN hX
        obtain ⟨hpc', hpf', -, -, hWf⟩ := BC.Value.WellFormed.resLoan_iff.mp hW
        exact .resLoanDeadRight rfl hd hpc' (hpc'.symm.trans hpf')
          (ih _ _ _ hlt hwf (.mutLoan _ f') (BC.Value.WellFormed.mutLoan_iff.mpr hWf)
            (by simp only [SymbolFacts.resolve]))
    | box hv ht hi ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst hv ht
        obtain ⟨x', rfl, rfl⟩ := SymbolFacts.resolve_eq_box hN hX
        exact .box rfl rfl
          (ih _ _ _ (by simp only [Value.box.sizeOf_spec] at hlt; omega) hwf x' (BC.Value.WellFormed.box_iff.mp hW) rfl)
    | tuple hv ht hlen hc ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst hv ht
        obtain ⟨τs', rfl, rfl⟩ := SymbolFacts.resolve_eq_tuple hN hX
        have hWs := BC.Value.WellFormed.tuple_iff.mp hW
        refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
        intro i hi
        have hsz := Values.getElem_sizeOf_lt _ i hi
        exact ih i hi _ _ _ (by simp only [Value.tuple.sizeOf_spec] at hlt; omega)
          (Values.WellFormed.get hwf i hi) _ (hWs _ (List.getElem_mem _))
          (by simp only [List.getElem_map])
    | botBot hv ht hc =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        rw [SymbolFacts.resolve_eq_bot hN hX]
        exact .botBot hv rfl hc
    | botEnter hv hi ih =>
        intro hlt hwf τ' hW hX
        subst hv
        exact .botEnter rfl
          (ih _ _ _ (by simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec] at hlt; omega) hwf.2.2.1 τ' hW hX)
    | bot ht hc =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        rw [SymbolFacts.resolve_eq_bot hN hX]
        exact .bot rfl hc
    | shrLoanLeft hv hi ih =>
        intro hlt hwf τ' hW hX
        subst hv
        exact .shrLoanLeft rfl (ih _ _ _ (by simp only [Value.shrLoan.sizeOf_spec] at hlt; omega) hwf.2 τ' hW hX)
    | mutLoanRight ht hi ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        obtain ⟨x', rfl, rfl⟩ := SymbolFacts.resolve_eq_mutLoan hN hX
        exact .mutLoanRight rfl (ih _ _ _ hlt hwf x' (BC.Value.WellFormed.mutLoan_iff.mp hW) rfl)
    | shrLoanRight ht hi ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        obtain ⟨x', rfl, rfl⟩ := SymbolFacts.resolve_eq_shrLoan hN hX
        exact .shrLoanRight rfl (ih _ _ _ hlt hwf x' (BC.Value.WellFormed.shrLoan_iff.mp hW) rfl)
    | @mutBorrowDeadRight Γ S v τ α τ_p τ_c ht hd hc =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        obtain ⟨p', c', rfl, rfl, rfl⟩ := SymbolFacts.resolve_eq_mutBorrow hN hX
        have hcr := SymbolFacts.compat_resolve S hW
        simp only [SymbolFacts.resolve] at hcr
        exact .mutBorrowDeadRight rfl hd (hc.compat hcr.symm)
    | @shrBorrowDeadRight Γ S v τ α τ_b ht hd hc =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        obtain ⟨b', rfl, rfl⟩ := SymbolFacts.resolve_eq_shrBorrow hN hX
        have hcr := SymbolFacts.compat_resolve S hW
        simp only [SymbolFacts.resolve] at hcr
        exact .shrBorrowDeadRight rfl hd (hc.compat hcr.symm)
    | @adt Γ S v τ T T_d n cons αs? τs αs' τs' τf vs hv ht hd hlenα hlenτ hc hn hf hlen hfields ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst hv ht hf
        obtain ⟨τs'', rfl, rfl⟩ := SymbolFacts.resolve_eq_adt hN hX
        have hargs := (BC.Value.WellFormed.adt_iff.mp hW).2
        refine .adt rfl rfl hd hlenα (by simpa only [List.length_map] using hlenτ) ?_ hn rfl
          (by rw [hlen]; exact SymbolFacts.fieldTypes_length_eq _ _ _ _ _ _) ?_
        · intro j hj
          have hcj := hc j hj
          simp only [List.getElem_map] at hcj
          exact SymbolFacts.compat_of_resolve_right hcj (hargs _ (List.getElem_mem _))
        · intro k hk hk'
          have hk₀ := hlen ▸ hk
          have hwk := Values.WellFormed.get hwf.2.1 k hk
          have hres := (hfields k hk hk₀).trans hD hwk
            (SymbolFacts.fieldTypes_resolve_shared hD S hd hW hn k hk' Γ).2
          have hsz := Values.getElem_sizeOf_lt vs k hk
          exact SharedSubtypeVT.restore_target_lt hD N hres
            (by simp only [Value.adt.sizeOf_spec] at hlt; omega) hwk _
            (BC.TypeDecl.fieldTypes_wellFormed hD hd hW k hk') rfl
    | cons hv ht hlenτ hc hlen hfields ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst hv ht
        obtain ⟨μs', rfl, rfl⟩ := SymbolFacts.resolve_eq_cons hN hX
        have hWμ := (BC.Value.WellFormed.cons_iff.mp hW).2.2
        refine .cons rfl rfl hlenτ hc (by simpa only [List.length_map] using hlen) ?_
        intro k hk
        have hsz := Values.getElem_sizeOf_lt _ k hk
        exact ih k hk _ _ _ (by simp only [Value.adt.sizeOf_spec] at hlt; omega)
          (Values.WellFormed.get hwf.2.1 k hk) _ (hWμ _ (List.getElem_mem _))
          (by simp only [List.getElem_map])
    | symbolicElim hv ht hi ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        rw [SymbolFacts.resolve_eq_lit hN hX]
        exact .symbolicElim hv rfl hi
    | symbolicSubtype hv ht hi ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        rw [SymbolFacts.resolve_eq_symbolic hN hX]
        exact .symbolicSubtype hv rfl hi
    | ifThenElseTrue hv ht hi hs hw ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst hv ht
        obtain ⟨a', b', rfl, -, rfl, rfl⟩ := SymbolFacts.resolve_eq_ifThenElse hN hX
        obtain ⟨-, hWa, -⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hW
        exact .ifThenElseTrue rfl rfl
          (ih _ _ _ (by simp only [Value.ifThenElse.sizeOf_spec] at hlt; omega) hwf.1 a' hWa rfl) hs.of_resolve_right hW
    | ifThenElseFalse hv ht hs hi hw ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst hv ht
        obtain ⟨a', b', rfl, -, rfl, rfl⟩ := SymbolFacts.resolve_eq_ifThenElse hN hX
        obtain ⟨-, -, hWb⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hW
        exact .ifThenElseFalse rfl rfl hs.of_resolve_right
          (ih _ _ _ (by simp only [Value.ifThenElse.sizeOf_spec] at hlt; omega) hwf.1 b' hWb rfl) hW
    | ifThenElseElim hv hi hs ih =>
        intro hlt hwf τ' hW hX
        subst hv hX
        exact .ifThenElseElim rfl (ih _ _ _ (by simp only [Value.ifThenElse.sizeOf_spec] at hlt; omega) hwf.1 τ' hW rfl)
          hs.of_resolve_right
    | ifThenElseKnownElim hv hguard hi ih =>
        intro hlt hwf τ' hW hX
        subst hv
        exact .ifThenElseKnownElim rfl hguard
          (ih _ _ _ (by simp only [Value.ifThenElse.sizeOf_spec] at hlt; omega) hwf.1 τ' hW hX)
    | ifThenElseKnownIntroTrue ht hguard hi hc hw ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        obtain ⟨a', b', -, hnone, -, -⟩ := SymbolFacts.resolve_eq_ifThenElse hN hX
        exact absurd (hguard.symm.trans hnone) (Option.some_ne_none _)
    | ifThenElseKnownIntroFalse ht hguard hi hc hw ih =>
        intro hlt hwf
        refine SharedSubtypeVT.peel_known (fun τ' hN hW hX => ?_)
        subst ht
        obtain ⟨a', b', -, hnone, -, -⟩ := SymbolFacts.resolve_eq_ifThenElse hN hX
        exact absurd (hguard.symm.trans hnone) (Option.some_ne_none _)

/-- **Backward resolution.** -/
theorem SharedSubtypeVT.restore_target {Δ : TyVarCtx} {Γ Γwf : LftCtx} {S : SymbolFacts}
    {Αwf : BC.LftSet} {allowDead : Bool} {v : Value} {τ' : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf S Αwf allowDead)
    (h : SharedSubtypeVT D Δ Γ S v (S.resolve τ'))
    (hw' : τ'.WellFormed D Δ.toBC) :
    SharedSubtypeVT D Δ Γ S v τ' :=
  SharedSubtypeVT.restore_target_lt hD (sizeOf v + 1) h (Nat.lt_succ_self _) hwf τ' hw' rfl

/-- `SharedSubtypeVT.trans` for a resolved BC step `⌊τ⌋_S ⊑ ⌊τ'⌋_S` into a
    well-formed raw target: resolve the source view, compose by raw
    `SharedSubtypeVT.trans`, and restore the raw target. -/
theorem SharedSubtypeVT.trans_resolved {Δ : TyVarCtx} {Γ Γwf : LftCtx} {S : SymbolFacts}
    {Αwf : BC.LftSet} {allowDead : Bool} {v : Value} {τ τ' : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf S Αwf allowDead)
    (hguard : Value.GuardsKnown S v)
    (h : SharedSubtypeVT D Δ Γ S v τ)
    (h' : ResolvedSharedSubtype D Δ.toBC Γ S τ τ')
    (hw' : τ'.WellFormed D Δ.toBC) :
    SharedSubtypeVT D Δ Γ S v τ' :=
  SharedSubtypeVT.restore_target hD hwf
    (SharedSubtypeVT.trans hD hwf (h.resolve_target hD hwf hguard) h') hw'

end BorrowCheck.LLBCA

end
