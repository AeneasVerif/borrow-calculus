/- Support-sensitive lifetime transport for frozen concretizations. -/
module

public import BorrowCheck.LLBCA.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.Frozen
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.ConstructorViewFrozen

@[expose] public section

namespace BorrowCheck.LLBCA.FrozenForget

/-- A substitution of optional lifetimes together with its semantic context
    action. Keeping the empty lifetime fixed is essential under `kill`. -/
structure LftMorphism (σ : Option Lifetime → Option Lifetime)
    (Γ Γ' : BC.LftCtx) : Prop where
  empty : σ none = none
  le : ∀ {α β}, BC.LftLe Γ α β → BC.LftLe Γ' (σ α) (σ β)
  dead : ∀ {α}, BC.LftDead Γ α → BC.LftDead Γ' (σ α)

/-- Morphisms transport the exact context used by a mutable-borrow
    forgettability premise, including when its lifetime maps to empty. -/
theorem LftMorphism.kill
    {σ : Option Lifetime → Option Lifetime} {Γ Γ' : BC.LftCtx}
    (h : LftMorphism σ Γ Γ') (α : Option Lifetime) :
    LftMorphism σ (Γ.kill α) (Γ'.kill (σ α)) := by
  have hkilled : BC.LftDead (Γ'.kill (σ α)) (σ α) := by
    cases hα : σ α with
    | none => exact .empty
    | some a =>
        apply BC.LftDead.mem
        simp [BC.LftLive, BC.LftCtx.kill]
  have hle : ∀ {β γ}, BC.LftLe (Γ.kill α) β γ →
      BC.LftLe (Γ'.kill (σ α)) (σ β) (σ γ) := by
    intro β γ hβγ
    refine BC.LftLe.rec
      (motive_1 := fun β γ _ => BC.LftLe (Γ'.kill (σ α)) (σ β) (σ γ))
      (motive_2 := fun β _ => BC.LftDead (Γ'.kill (σ α)) (σ β))
      ?refl ?assum ?trans ?deadLe ?mem ?empty ?leDead hβγ
    case refl =>
        intro β γ heq
        exact .refl (congrArg σ heq)
    case assum =>
        intro a b hc
        rw [BC.LftCtx.kill_constraints] at hc
        exact (h.le (.assum hc)).kill_mono _
    case trans =>
        intro a b c _ _ ihab ihbc
        exact .trans ihab ihbc
    case deadLe =>
        intro a b _ ih
        exact .deadLe ih
    case mem =>
        intro a ha
        by_cases halive : BC.LftLive Γ a
        · have heq : α = some a := by
            cases α with
            | none => exact (ha halive).elim
            | some b =>
                have hab : a = b := by
                  by_contra hne
                  exact ha ⟨halive, hne⟩
                subst b
                rfl
          simpa only [heq] using hkilled
        · exact (h.dead (.mem halive)).kill_mono _
    case empty =>
        rw [h.empty]
        exact .empty
    case leDead =>
        intro a b _ _ ihd ihab
        exact .leDead ihd ihab
  refine ⟨h.empty, hle, ?_⟩
  intro β hβ
  have hβnone := hle (BC.LftLe.deadLe (β := none) hβ)
  rw [h.empty] at hβnone
  exact .leDead .empty hβnone

open scoped Classical

/-- Only old frozen names are retained. Bottom payloads are deliberately not
    mentioned here: a lifetime morphism is not a claim of type equality. -/
noncomputable def keepFrozen (Γ : BC.LftCtx) : Option Lifetime → Option Lifetime
  | none => none
  | some a => if a ∈ Γ.frozen then some a else none

theorem keepFrozen_fixed {Γ : BC.LftCtx} {α : Option Lifetime}
    (h : BC.LftFrozenOpt Γ α) : keepFrozen Γ α = α := by
  cases α with
  | none => rfl
  | some a => exact if_pos h

/-- The source frozen-only constraints already contain semantic old-context
    order between frozen endpoints. Both endpoints are retained, so their
    images are target frozen-only assumptions, not merely raw Γ_f records. -/
theorem keepFrozen_morphism {Γ Γ_f : BC.LftCtx} (hle : Γ.Le Γ_f) :
    LftMorphism (keepFrozen Γ) Γ.frozenOnly Γ_f.frozenOnly := by
  have horder : ∀ {α β}, BC.LftLe Γ.frozenOnly α β →
      BC.LftLe Γ_f.frozenOnly (keepFrozen Γ α) (keepFrozen Γ β) := by
    intro α β hαβ
    refine BC.LftLe.rec
      (motive_1 := fun α β _ =>
        BC.LftLe Γ_f.frozenOnly (keepFrozen Γ α) (keepFrozen Γ β))
      (motive_2 := fun α _ =>
        BC.LftDead Γ_f.frozenOnly (keepFrozen Γ α))
      ?refl ?assum ?trans ?deadLe ?mem ?empty ?leDead hαβ
    case refl =>
        intro α β heq
        exact .refl (congrArg (keepFrozen Γ) heq)
    case assum =>
        intro a b hc
        simp only [keepFrozen, if_pos hc.1, if_pos hc.2.1]
        exact .assum ⟨hle.2.1 a hc.1, hle.2.1 b hc.2.1,
          hle.2.2 _ _ hc.2.2⟩
    case trans =>
        intro a b c _ _ ihab ihbc
        exact .trans ihab ihbc
    case deadLe =>
        intro a b _ ih
        exact .deadLe ih
    case mem =>
        intro a ha
        change a ∉ Γ.frozen at ha
        rw [keepFrozen, if_neg ha]
        exact .empty
    case empty => exact .empty
    case leDead =>
        intro a b _ _ ihd ihab
        exact .leDead ihd ihab
  refine ⟨rfl, horder, ?_⟩
  intro α hα
  exact .leDead .empty (horder (BC.LftLe.deadLe (β := none) hα))

theorem LftMorphism.comp
    {σ : Option Lifetime → Option Lifetime} {Γ Γ' : BC.LftCtx}
    (h : LftMorphism σ Γ Γ') {p : BC.Variance} {α β : Option Lifetime}
    (hcomp : BC.LftComp Γ p α β) : BC.LftComp Γ' p (σ α) (σ β) := by
  cases p with
  | covariant => exact h.le hcomp
  | contravariant => exact h.le hcomp
  | invariant => exact ⟨h.le hcomp.1, h.le hcomp.2⟩

/-- Existential ADT lifetime witnesses may use names outside the old frozen
    set. Lower those witnesses, not the original frozen header arguments. -/
theorem adtLftForgettable
    {D : BC.DeclCtx} {Γ Γ_f : BC.LftCtx} {T : String}
    {αs : List (Option Lifetime)}
    (hle : Γ.Le Γ_f)
    (hfrozen : ∀ α ∈ αs, BC.LftFrozenOpt Γ α)
    (h : BC.AdtLftForgettable D Γ.frozenOnly T αs) :
    BC.AdtLftForgettable D Γ_f.frozenOnly T αs := by
  obtain ⟨T_d, hd, βs, hlen, hcomp, hconstraints⟩ := h
  have hm := keepFrozen_morphism hle
  refine ⟨T_d, hd, βs.map (keepFrozen Γ), by simpa using hlen, ?_, ?_⟩
  · intro i hi
    have hc := hm.comp (hcomp i hi)
    rw [keepFrozen_fixed (hfrozen _ (List.getElem_mem hi))] at hc
    simpa only [List.getElem_map] using hc
  · intro c hc
    rw [← BC.TypeDecl.lftArg_map hm.empty, ← BC.TypeDecl.lftArg_map hm.empty]
    exact hm.le (hconstraints c hc)

private theorem allFrozen_iff {Γ : BC.LftCtx} (τ : BC.Value) :
    τ.AllFrozen Γ ↔ BCValueAllFrozenDeep Γ τ := by
  cases τ with
  | lit | var | bot => simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
  | tuple τs =>
      simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
      refine forall_congr' (fun τ => forall_congr' (fun hτ => ?_))
      have hsize := List.sizeOf_lt_of_mem hτ
      exact allFrozen_iff τ
  | mutBorrow α τ_p τ_c =>
      simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
      exact and_congr Iff.rfl (and_congr (allFrozen_iff τ_p) (allFrozen_iff τ_c))
  | shrBorrow α τ | mutLoan α τ | shrLoan α τ =>
      simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
      exact and_congr Iff.rfl (allFrozen_iff τ)
  | box τ =>
      simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
      exact allFrozen_iff τ
  | adt T αs τs =>
      simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
      exact and_congr Iff.rfl
        (forall_congr' (fun τ => forall_congr' (fun hτ => by
          have hsize := List.sizeOf_lt_of_mem hτ
          exact allFrozen_iff τ)))
  | cons T n αs τs υs =>
      simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
      exact and_congr Iff.rfl (and_congr
        (forall_congr' (fun τ => forall_congr' (fun hτ => by
          have hsize := List.sizeOf_lt_of_mem hτ
          exact allFrozen_iff τ)))
        (forall_congr' (fun υ => forall_congr' (fun hυ => by
          have hsize := List.sizeOf_lt_of_mem hυ
          exact allFrozen_iff υ))))
termination_by sizeOf τ
decreasing_by
  all_goals
    remove_invImage_assumptions
    simp_wf <;> omega

/-- Declaration consistency supplies exactly the lifetime support needed by
    the structural ADT forget rule. No well-formedness of type arguments or
    of their bottom metadata is assumed. -/
theorem fields_allFrozen
    {D : BC.DeclCtx} {Γ : BC.LftCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {n : Nat}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hn : n < T_d.constructors.length)
    (hlen : T_d.lifetimes.length = αs.length)
    (hfrozen : (BC.Value.adt T αs τs).AllFrozen Γ)
    {ρ : BC.Value} (hρ : ρ ∈ T_d.fieldTypes n αs τs) :
    ρ.AllFrozen Γ := by
  have hf := (allFrozen_iff _).mp hfrozen
  simp only [BCValueAllFrozenDeep] at hf
  apply (allFrozen_iff _).mpr
  obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hρ
  have hbound := ((hD.consistent hd).1 _ (BC.TypeDecl.ctor_mem hn) _ hυ).1
  have hnone := (hD.consistent hd).2.1 _ (BC.TypeDecl.ctor_mem hn) _ hυ
  exact BCValueAllFrozenDeep.substDecl hnone
    (fun a ha => hf.1 _ (T_d.lftArg_mem (hbound ha) hlen)) hf.2

/-- A sufficient subtyping transport obligation. All outer forget
    constructors, including structurally unfolded ADTs, reduce to it.
    This predicate does not assert that the obligation has been proved. -/
def SubtypeTransport (D : BC.DeclCtx) (Γ Γ_f : BC.LftCtx) : Prop :=
  ∀ {α : Option Lifetime} {τ_c τ_p : BC.Value},
    BC.LftFrozenOpt Γ α →
    τ_c.AllFrozen Γ → τ_p.AllFrozen Γ →
    BC.Forgettable D BC.TyVarCtx.empty Γ.frozenOnly ∅ true τ_c →
    BC.Forgettable D BC.TyVarCtx.empty Γ_f.frozenOnly ∅ true τ_c →
    BC.Subtype D BC.TyVarCtx.empty (Γ.frozenOnly.kill α) ∅ τ_c τ_p →
    BC.Subtype D BC.TyVarCtx.empty (Γ_f.frozenOnly.kill α) ∅ τ_c τ_p

/-- Constructor-by-constructor reduction to the precise mutable-borrow
    subtype obligation. This is a conditional support theorem, not the
    completed loop transport theorem. -/
theorem forget_of_subtypeTransport
    {D : BC.DeclCtx} {Γ Γ_f : BC.LftCtx} {τ : BC.Value} {inside : Bool}
    (hD : D.WellFormed) (hle : Γ.Le Γ_f)
    (hsub : SubtypeTransport D Γ Γ_f)
    (h : BC.Forgettable D BC.TyVarCtx.empty Γ.frozenOnly ∅ inside τ)
    (hfrozen : τ.AllFrozen Γ) :
    BC.Forgettable D BC.TyVarCtx.empty Γ_f.frozenOnly ∅ inside τ := by
  refine BC.Forgettable.rec
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ₀ Α inside τ _ =>
      Γ₀ = Γ.frozenOnly → Α = ∅ → τ.AllFrozen Γ →
      BC.Forgettable D BC.TyVarCtx.empty Γ_f.frozenOnly ∅ inside τ)
    ?sRefl ?sTrans ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
    ?sShrLoanSubsumed ?sBox ?sTuple ?sBot
    ?sMutBorrowDeadRight ?sShrBorrowDeadRight ?sMutLoanDeadLeft ?sShrLoanDeadLeft
    ?sMutLoanRight ?sMutLoanSame ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct
    ?sCovariant ?sContravariant ?sInvariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot h rfl rfl hfrozen
  case sRefl | sTrans | sMutBorrow | sShrBorrow | sMutLoan | sShrLoan
    | sShrLoanSubsumed | sBox | sTuple | sBot
    | sMutBorrowDeadRight | sShrBorrowDeadRight | sMutLoanDeadLeft | sShrLoanDeadLeft
    | sMutLoanRight | sMutLoanSame | sShrLoanRight | sAdt | sCons | sConsAdt
    | sAdtStruct | sCovariant | sContravariant | sInvariant =>
      intros
      trivial
  case fVar =>
      intro Γ₀ Α inside inside' v name hv hc hi hΓ hΑ hf
      exact hc.elim
  case fBox =>
      intro Γ₀ Α inside v τ hv hτ ih hΓ hΑ hf
      subst hv
      rw [BC.Value.AllFrozen] at hf
      exact .box rfl (ih hΓ hΑ hf)
  case fTuple =>
      intro Γ₀ Α inside v τs hv hτ ih hΓ hΑ hf
      subst hv
      rw [BC.Value.AllFrozen] at hf
      exact .tuple rfl (fun i hi => ih i hi hΓ hΑ (hf _ (List.getElem_mem hi)))
  case fLit =>
      intro Γ₀ Α inside v l hv hΓ hΑ hf
      exact .lit hv
  case fMutBorrow =>
      intro Γ₀ Α inside v α τ_p τ_c hv hpc hc ihpc ihc hΓ hΑ hf
      subst hv
      subst Γ₀
      rw [BC.Value.AllFrozen] at hf
      have hc' := ihc rfl rfl hf.2.2
      exact .mutBorrow rfl (hsub hf.1 hf.2.2 hf.2.1 hc hc' hpc) hc'
  case fShrBorrow =>
      intro Γ₀ Α inside v α τ hv hΓ hΑ hf
      exact .shrBorrow hv
  case fMutLoan =>
      intro Γ₀ Α inside v α τ hv hτ hallow ih hΓ hΑ hf
      subst hv
      subst Γ₀
      rw [BC.Value.AllFrozen] at hf
      apply BC.Forgettable.mutLoan rfl (ih rfl hΑ hf.2)
      rcases hallow with hi | hd
      · exact .inl hi
      · have hd' := (keepFrozen_morphism hle).dead hd
        rw [keepFrozen_fixed hf.1] at hd'
        exact .inr hd'
  case fShrLoan =>
      intro Γ₀ Α inside v α τ hv hτ hallow ih hΓ hΑ hf
      subst hv
      subst Γ₀
      subst Α
      rw [BC.Value.AllFrozen] at hf
      apply BC.Forgettable.shrLoan rfl (ih rfl rfl hf.2)
      rcases hallow with hi | hd | ⟨β, hβ, hleβ⟩
      · exact .inl hi
      · have hd' := (keepFrozen_morphism hle).dead hd
        rw [keepFrozen_fixed hf.1] at hd'
        exact .inr (.inl hd')
      · exact (Finset.notMem_empty β hβ).elim
  case fAdt =>
      intro Γ₀ Α inside v T T_d C αs τs hv hd hlenα hlenτ hclause hi hlfts
        hargs ih hΓ hΑ hf
      subst hv
      subst Γ₀
      rw [BC.Value.AllFrozen] at hf
      exact .adt rfl hd hlenα hlenτ hclause hi
        (adtLftForgettable hle hf.1 hlfts)
        (fun j hj inside_j hsel => ih j hj inside_j hsel rfl rfl
          (hf.2 _ (List.getElem_mem hj)))
  case fCons =>
      intro Γ₀ Α inside v T T_d n αs τs υs hv hd hlenα hlenτ hn hlenυ
        hfields ih hΓ hΑ hf
      subst hv
      rw [BC.Value.AllFrozen] at hf
      exact .cons rfl hd hlenα hlenτ hn hlenυ
        (fun k hk => ih k hk hΓ hΑ (hf.2.2 _ (List.getElem_mem hk)))
  case fStruct =>
      intro Γ₀ Α inside v T T_d αs τs τf hv hd hlenα hlenτ hone hfields
        hforget ih hΓ hΑ hf
      subst hv
      subst τf
      refine .struct rfl hd hlenα hlenτ hone rfl (fun k hk => ?_)
      exact ih k hk hΓ hΑ
        (fields_allFrozen hD hd (by omega) hlenα hf (List.getElem_mem hk))
  case fBot =>
      intro Γ₀ Α inside v τ hv hΓ hΑ hf
      exact .bot hv

end BorrowCheck.LLBCA.FrozenForget

end
