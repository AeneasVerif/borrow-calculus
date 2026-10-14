/- Support-sensitive lifetime transport for frozen concretizations. -/
module

public import BorrowCheck.LLBCA.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.Frozen
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorViewFrozen

@[expose] public section

namespace BorrowCheck.LLBCA.FrozenForget

/-- A substitution of optional lifetimes together with its semantic context
    action. Keeping the empty lifetime fixed is essential under `kill`. The
    action on lifetimes of types maps the free part only (`LftVar.mapFree`):
    bound lifetimes are left unchanged. -/
structure LftMorphism (σ : Option Lifetime → Option Lifetime)
    (Γ Γ' : BC.LftCtx) : Prop where
  empty : σ none = none
  le : ∀ {α β}, BC.LftLe Γ α β →
    BC.LftLe Γ' (BC.LftVar.mapFree σ α) (BC.LftVar.mapFree σ β)
  dead : ∀ {α}, BC.LftDead Γ α → BC.LftDead Γ' (BC.LftVar.mapFree σ α)

/-- Mapping the free part of a lifetime without bound part. -/
theorem mapFree_ofOpt (σ : Option Lifetime → Option Lifetime) (a : Option Lifetime) :
    BC.LftVar.mapFree σ (BC.LftVar.ofOpt a) = BC.LftVar.ofOpt (σ a) := by
  cases a with
  | none => rfl
  | some a => rfl

theorem LftMorphism.mapFree_none
    {σ : Option Lifetime → Option Lifetime} {Γ Γ' : BC.LftCtx}
    (h : LftMorphism σ Γ Γ') : BC.LftVar.mapFree σ none = none := by
  change BC.LftVar.ofOpt (σ none) = none
  rw [h.empty]
  rfl

/-- `LftMorphism.kill` at a lifetime without bound part. -/
private theorem LftMorphism.kill_ofOpt
    {σ : Option Lifetime → Option Lifetime} {Γ Γ' : BC.LftCtx}
    (h : LftMorphism σ Γ Γ') (a : Option Lifetime) :
    LftMorphism σ (Γ.kill (BC.LftVar.ofOpt a)) (Γ'.kill (BC.LftVar.ofOpt (σ a))) := by
  have hkilled : BC.LftDead (Γ'.kill (BC.LftVar.ofOpt (σ a))) (BC.LftVar.ofOpt (σ a)) := by
    cases σ a with
    | none => exact .empty
    | some c => exact BC.LftDead.killed Γ' (some c)
  have hdead : ∀ {β}, BC.LftDead (Γ.kill (BC.LftVar.ofOpt a)) β →
      BC.LftDead (Γ'.kill (BC.LftVar.ofOpt (σ a))) (BC.LftVar.mapFree σ β) := by
    intro β hd
    cases hd with
    | @mem b hb =>
        by_cases halive : BC.LftLive Γ b
        · have hle := h.le (BC.LftLive.le_of_not_live_kill halive hb)
          rw [mapFree_ofOpt] at hle
          exact .leDead hkilled (hle.kill_mono _)
        · exact (h.dead (.mem halive)).kill_mono _
    | empty =>
        rw [h.mapFree_none]
        exact .empty
  have hle : ∀ {β γ}, BC.LftLe (Γ.kill (BC.LftVar.ofOpt a)) β γ →
      BC.LftLe (Γ'.kill (BC.LftVar.ofOpt (σ a)))
        (BC.LftVar.mapFree σ β) (BC.LftVar.mapFree σ γ) := by
    intro β γ hβγ
    induction hβγ with
    | refl heq =>
        exact .refl (congrArg _ heq)
    | assum hc =>
        exact (h.le (.assum (Γ.kill_constraints_subset _ hc))).kill_mono _
    | trans h₁ h₂ ihab ihbc =>
        exact .trans ihab ihbc
    | deadLe hd =>
        exact .deadLe (hdead hd)
  exact ⟨h.empty, hle, hdead⟩

/-- Morphisms transport the exact context used by a mutable-borrow
    forgettability premise, including when its lifetime maps to empty. -/
theorem LftMorphism.kill
    {σ : Option Lifetime → Option Lifetime} {Γ Γ' : BC.LftCtx}
    (h : LftMorphism σ Γ Γ') (α : Option BC.LftVar) :
    LftMorphism σ (Γ.kill α) (Γ'.kill (BC.LftVar.mapFree σ α)) := by
  rcases α with _ | (a | b)
  · exact h.kill_ofOpt none
  · exact h.kill_ofOpt (some a)
  · exact h

open scoped Classical

/-- Only old frozen names are retained. Bottom payloads are deliberately not
    mentioned here: a lifetime morphism is not a claim of type equality. -/
noncomputable def keepFrozen (Γ : BC.LftCtx) : Option Lifetime → Option Lifetime
  | none => none
  | some a => if a ∈ Γ.frozen then some a else none

theorem keepFrozen_fixed {Γ : BC.LftCtx} {α : Option BC.LftVar}
    (h : BC.LftFrozenOptOrBound Γ α) : BC.LftVar.mapFree (keepFrozen Γ) α = α := by
  rcases α with _ | (a | b)
  · exact h.elim
  · change BC.LftVar.ofOpt (if a ∈ Γ.frozen then some a else none) = _
    rw [if_pos (show a ∈ Γ.frozen from h)]
    rfl
  · rfl

/-- The source frozen-only constraints already contain semantic old-context
    order between frozen endpoints. Both endpoints are retained, so their
    images are target frozen-only assumptions, not merely raw Γ_f records. -/
theorem keepFrozen_morphism {Γ Γ_f : BC.LftCtx} (hle : Γ.Le Γ_f) :
    LftMorphism (keepFrozen Γ) Γ.frozenOnly Γ_f.frozenOnly := by
  have hdead : ∀ {α}, BC.LftDead Γ.frozenOnly α →
      BC.LftDead Γ_f.frozenOnly (BC.LftVar.mapFree (keepFrozen Γ) α) := by
    intro α hd
    cases hd with
    | @mem a ha =>
        change _ ∉ Γ.frozen at ha
        change BC.LftDead _ (BC.LftVar.ofOpt (if a ∈ Γ.frozen then some a else none))
        rw [if_neg ha]
        exact .empty
    | empty => exact .empty
  have horder : ∀ {α β}, BC.LftLe Γ.frozenOnly α β →
      BC.LftLe Γ_f.frozenOnly (BC.LftVar.mapFree (keepFrozen Γ) α)
        (BC.LftVar.mapFree (keepFrozen Γ) β) := by
    intro α β hαβ
    induction hαβ with
    | refl heq =>
        exact .refl (congrArg _ heq)
    | @assum a b hc =>
        have hc := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
        change BC.LftLe _ (BC.LftVar.ofOpt (if a ∈ Γ.frozen then some a else none))
          (BC.LftVar.ofOpt (if b ∈ Γ.frozen then some b else none))
        rw [if_pos hc.1, if_pos hc.2.1]
        exact .assum (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
          ⟨hle.2.1 a hc.1, hle.2.1 b hc.2.1, hle.2.2 _ _ hc.2.2⟩)
    | trans h₁ h₂ ihab ihbc =>
        exact .trans ihab ihbc
    | deadLe hd =>
        exact .deadLe (hdead hd)
  exact ⟨rfl, horder, hdead⟩

theorem LftMorphism.comp
    {σ : Option Lifetime → Option Lifetime} {Γ Γ' : BC.LftCtx}
    (h : LftMorphism σ Γ Γ') {p : BC.Variance} {α β : Option BC.LftVar}
    (hcomp : BC.LftComp Γ p α β) :
    BC.LftComp Γ' p (BC.LftVar.mapFree σ α) (BC.LftVar.mapFree σ β) := by
  cases p with
  | covariant => exact h.le hcomp
  | contravariant => exact h.le hcomp
  | invariant => exact ⟨h.le hcomp.1, h.le hcomp.2⟩

/-- Morphisms transport the lifetime condition of the structural ADT forget
    rule, at arguments that the morphism fixes. -/
theorem LftMorphism.adtLftForgettable
    {σ : Option Lifetime → Option Lifetime} {D : BC.DeclCtx} {Γ Γ' : BC.LftCtx}
    {T : String} {αs : List (Option BC.LftVar)}
    (hm : LftMorphism σ Γ Γ')
    (hfixed : ∀ α ∈ αs, BC.LftVar.mapFree σ α = α)
    (h : BC.AdtLftForgettable D Γ T αs) :
    BC.AdtLftForgettable D Γ' T αs := by
  obtain ⟨T_d, hd, βs, hlen, hcomp, hconstraints⟩ := h
  refine ⟨T_d, hd, βs.map (BC.LftVar.mapFree σ), by simpa using hlen, ?_, ?_⟩
  · intro i hi
    have hc := hm.comp (hcomp i hi)
    rw [hfixed _ (List.getElem_mem hi)] at hc
    simpa only [List.getElem_map] using hc
  · intro c hc
    rw [← BC.TypeDecl.lftArg_map hm.mapFree_none, ← BC.TypeDecl.lftArg_map hm.mapFree_none]
    exact hm.le (hconstraints c hc)

/-- Existential ADT lifetime witnesses may use names outside the old frozen
    set. Lower those witnesses, not the original frozen header arguments. -/
theorem adtLftForgettable
    {D : BC.DeclCtx} {Γ Γ_f : BC.LftCtx} {T : String}
    {αs : List (Option BC.LftVar)}
    (hle : Γ.Le Γ_f)
    (hfrozen : ∀ α ∈ αs, BC.LftFrozenOptOrBound Γ α)
    (h : BC.AdtLftForgettable D Γ.frozenOnly T αs) :
    BC.AdtLftForgettable D Γ_f.frozenOnly T αs :=
  (keepFrozen_morphism hle).adtLftForgettable
    (fun α hα => keepFrozen_fixed (hfrozen α hα)) h

private theorem frozenOrBound_iff {Γ : BC.LftCtx} (α : Option BC.LftVar) :
    BC.LftFrozenOptOrBound Γ α ↔ LftFrozenOrBound Γ α := by
  rcases α with _ | (a | b)
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl

private theorem allFrozen_iff {Γ : BC.LftCtx} (τ : BC.Value) :
    τ.AllFrozen Γ ↔ BCValueAllFrozenDeep Γ τ := by
  cases τ with
  | lit | var | bot => simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
  | fnPtr n C τs τ =>
      simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
      refine and_congr Iff.rfl
        (and_congr (forall_congr' (fun τ' => forall_congr' (fun hτ' => ?_))) (allFrozen_iff τ))
      have hsize := List.sizeOf_lt_of_mem hτ'
      exact allFrozen_iff τ'
  | tuple τs =>
      simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
      refine forall_congr' (fun τ => forall_congr' (fun hτ => ?_))
      have hsize := List.sizeOf_lt_of_mem hτ
      exact allFrozen_iff τ
  | mutBorrow α τ_p τ_c =>
      simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
      exact and_congr (frozenOrBound_iff α) (and_congr (allFrozen_iff τ_p) (allFrozen_iff τ_c))
  | resLoan α τ_p τ_c β τ_f =>
      simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
      exact and_congr (frozenOrBound_iff α) (and_congr (frozenOrBound_iff β)
        (and_congr (allFrozen_iff τ_p) (and_congr (allFrozen_iff τ_c) (allFrozen_iff τ_f))))
  | resBorrow α τ_p β τ_f =>
      simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
      exact and_congr (frozenOrBound_iff α) (and_congr (frozenOrBound_iff β)
        (and_congr (allFrozen_iff τ_p) (allFrozen_iff τ_f)))
  | shrBorrow α τ | mutLoan α τ | shrLoan α τ =>
      simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
      exact and_congr (frozenOrBound_iff α) (allFrozen_iff τ)
  | box τ =>
      simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
      exact allFrozen_iff τ
  | adt T αs τs =>
      simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
      exact and_congr (forall₂_congr (fun α _ => frozenOrBound_iff α))
        (forall_congr' (fun τ => forall_congr' (fun hτ => by
          have hsize := List.sizeOf_lt_of_mem hτ
          exact allFrozen_iff τ)))
  | cons T n τs υs =>
      simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
      exact forall_congr' (fun υ => forall_congr' (fun hυ => by
          have hsize := List.sizeOf_lt_of_mem hυ
          exact allFrozen_iff υ))
  | symbolic s τ_lit =>
      simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
  | ifThenElse s τ₀ τ₁ =>
      simp only [BC.Value.AllFrozen, BCValueAllFrozenDeep]
      exact and_congr (allFrozen_iff τ₀) (allFrozen_iff τ₁)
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
    {αs : List (Option BC.LftVar)} {τs : List BC.Value} {n : Nat}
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
    It is quantified over checking contexts because nested reserved loans
    recursively kill frozen lifetimes before checking their future guards.
    This predicate does not assert that the obligation has been proved. -/
def SubtypeTransport (D : BC.DeclCtx) (Γ : BC.LftCtx) : Prop :=
  ∀ {K K' : BC.LftCtx}, LftMorphism (keepFrozen Γ) K K' →
  ∀ {α : Option BC.LftVar} {τ_c τ_p : BC.Value},
    BC.LftFrozenOptOrBound Γ α →
    τ_c.AllFrozen Γ → τ_p.AllFrozen Γ →
    BC.Forgettable D BC.TyVarCtx.empty K ∅ true τ_c →
    BC.Forgettable D BC.TyVarCtx.empty K' ∅ true τ_c →
    BC.Subtype D BC.TyVarCtx.empty (K.kill α) ∅ τ_c τ_p →
    BC.Subtype D BC.TyVarCtx.empty (K'.kill α) ∅ τ_c τ_p

/-- Constructor-by-constructor reduction to the precise mutable-borrow
    subtype obligation. This is a conditional support theorem, not the
    completed loop transport theorem. -/
theorem forget_of_subtypeTransport
    {D : BC.DeclCtx} {Γ Γ_f : BC.LftCtx} {τ : BC.Value} {inside : Bool}
    (hD : D.WellFormed) (hle : Γ.Le Γ_f)
    (hsub : SubtypeTransport D Γ)
    (h : BC.Forgettable D BC.TyVarCtx.empty Γ.frozenOnly ∅ inside τ)
    (hfrozen : τ.AllFrozen Γ) :
    BC.Forgettable D BC.TyVarCtx.empty Γ_f.frozenOnly ∅ inside τ := by
  have key : ∀ {K : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
      BC.Forgettable D BC.TyVarCtx.empty K Α inside τ →
      ∀ K', LftMorphism (keepFrozen Γ) K K' → Α = ∅ → τ.AllFrozen Γ →
        BC.Forgettable D BC.TyVarCtx.empty K' ∅ inside τ := by
    intro K Α inside τ h
    apply BC.Forgettable.recSub (t := h)
      (motive_1 := fun _ _ _ _ _ => True)
      (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun Γ₀ Α inside τ _ =>
        ∀ K', LftMorphism (keepFrozen Γ) Γ₀ K' → Α = ∅ → τ.AllFrozen Γ →
          BC.Forgettable D BC.TyVarCtx.empty K' ∅ inside τ)
    case refl | transRule | mutBorrow | shrBorrow | mutLoan | shrLoan
      | shrLoanSubsumed | box | tuple | bot
      | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight | mutLoanSame | shrLoanRight
      | adt | cons | consAdt | adtStruct | resLoan | resBorrow | resLoanActivate
      | resBorrowActivate | resLoanDeadRight | resBorrowRight | covariant | contravariant | invariant
      | literalValue | symbolicElim | symbolicSubtype | ifThenElse | fnPtr =>
        intros; trivial
    case fFnPtr =>
        intros
        exact .fnPtr (by assumption)
    case fVar =>
        intros
        rename_i hc K' hm hΑ hf
        exact hc.elim
    case fBox =>
        intro K Α inside v τ hv ht ih K' hm hΑ hf
        subst v
        simp only [BC.Value.AllFrozen] at hf
        exact .box rfl (ih K' hm hΑ hf)
    case fTuple =>
        intro K Α inside v ts hv ht ih K' hm hΑ hf
        subst v
        simp only [BC.Value.AllFrozen] at hf
        exact .tuple rfl (fun i hi => ih i hi K' hm hΑ (hf _ (List.getElem_mem hi)))
    case fLit =>
        intros
        exact .lit (by assumption)
    case fMutBorrow =>
        intro K Α inside v α p c hv hc hf ihc ihf K' hm hΑ hall
        subst v
        simp only [BC.Value.AllFrozen] at hall
        have hfc := ihf K' hm rfl hall.2.2
        exact .mutBorrow rfl (hsub hm hall.1 hall.2.2 hall.2.1 hf hfc hc) hfc
    case fShrBorrow =>
        intros
        exact .shrBorrow (by assumption)
    case fMutLoan =>
        intro K Α inside v α τ hv hf ha ih K' hm hΑ hall
        subst v
        simp only [BC.Value.AllFrozen] at hall
        refine .mutLoan rfl (ih K' hm hΑ hall.2) ?_
        rcases ha with hi | hd
        · exact .inl hi
        · exact .inr (by simpa only [keepFrozen_fixed hall.1] using hm.dead hd)
    case fShrLoan =>
        intro K Α inside v α τ hv hf ha ih K' hm hΑ hall
        subst v; subst Α
        simp only [BC.Value.AllFrozen] at hall
        refine .shrLoan rfl (ih K' hm rfl hall.2) ?_
        rcases ha with hi | hd | ⟨β, hβ, hleβ⟩
        · exact .inl hi
        · exact .inr (.inl (by simpa only [keepFrozen_fixed hall.1] using hm.dead hd))
        · exact (Finset.notMem_empty β hβ).elim
    case fResLoan =>
        intro K Α inside v α β p c f hv hmb hfl ihmb ihfl K' hm hΑ hall
        subst v
        simp only [BC.Value.AllFrozen] at hall
        exact .resLoan rfl
          (ihmb K' hm hΑ (by
            simp only [BC.Value.AllFrozen]
            exact ⟨hall.1, hall.2.2.1, hall.2.2.2.1⟩))
          (ihfl K' hm hΑ (by
            simp only [BC.Value.AllFrozen]
            exact ⟨hall.2.1, hall.2.2.2.2⟩))
    case fResBorrow =>
        intro K Α inside v α β p f hv hf ih K' hm hΑ hall
        subst v
        simp only [BC.Value.AllFrozen] at hall
        exact .resBorrow rfl (ih K' hm hΑ (by
          simp only [BC.Value.AllFrozen]
          exact ⟨hall.2.1, hall.2.2.2, hall.2.2.1⟩))
    case fAdt =>
        intro K Α inside v T Td as ts hv hd hlenA hlenT hlft hargs ih K' hm hΑ hall
        subst v
        simp only [BC.Value.AllFrozen] at hall
        have hlf : BC.AdtLftForgettable D K' T as :=
          hm.adtLftForgettable (fun α hα => keepFrozen_fixed (hall.1 α hα)) hlft
        exact .adt rfl hd hlenA hlenT hlf
          (fun j hj hs => ih j hj hs K' hm rfl (hall.2 _ (List.getElem_mem hj)))
    case fCons =>
        intro K Α inside v T Td n ts vs hv hd hlenT hn hlenV hf ih K' hm hΑ hall
        subst v
        simp only [BC.Value.AllFrozen] at hall
        exact .cons rfl hd hlenT hn hlenV
          (fun i hi => ih i hi K' hm hΑ (hall _ (List.getElem_mem hi)))
    case fStruct =>
        intro K Α inside v T Td as ts fs hv hd hlenA hlenT hn hfs hf ih K' hm hΑ hall
        subst v; subst fs
        exact .struct rfl hd hlenA hlenT hn rfl (fun i hi =>
          ih i hi K' hm hΑ (fields_allFrozen hD hd (by omega) hlenA hall (List.getElem_mem hi)))
    case fBot =>
        intros
        exact .bot (by assumption)
    case fSymbolic =>
        intros
        exact .symbolic (by assumption)
    case fIfThenElse =>
        intro K Α inside v τ₀ τ₁ s hv h₀ h₁ ih₀ ih₁ K' hm hΑ hall
        subst v
        simp only [BC.Value.AllFrozen] at hall
        exact .ifThenElse rfl (ih₀ K' hm hΑ hall.1) (ih₁ K' hm hΑ hall.2)
  exact key h Γ_f.frozenOnly (keepFrozen_morphism hle) rfl hfrozen

end BorrowCheck.LLBCA.FrozenForget

end
