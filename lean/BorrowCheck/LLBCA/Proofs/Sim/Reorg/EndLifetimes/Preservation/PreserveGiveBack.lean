module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBackSharedEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveHard
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.ReturnReservedPairs
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ReservedEndpointTransport

@[expose] public section

namespace BorrowCheck.LLBCA

private inductive ReturnObservation where
  | literal (raw : BC.Literal.Val)
  | symbolic (s : SymbolId) (raw : BC.Literal.Val)
  | conditional (s : SymbolId) (b : Bool)

private def Value.returnObservations : Value → List ReturnObservation
  | .lit lv => [.literal lv.lit]
  | .symbolic s lv => [.literal lv.lit, .symbolic s lv.lit]
  | .ifThenElse s b child _ => .conditional s b :: child.returnObservations
  | .tuple vs | .adt _ _ _ _ _ vs => vs.flatMap Value.returnObservations
  | .var _ child | .box child | .mutBorrow _ _ _ _ child
  | .cyclicMutBorrow _ _ _ _ child | .virtualMutLoan _ _ child _ _
  | .fakeMutLoan _ child | .shrLoan _ _ _ child | .resLoan _ _ _ _ _ child _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ child | .activatedResBorrow _ _ _ _ child
  | .cyclicResLoan _ _ _ _ _ _ child => child.returnObservations
  | .deadMutBorrow _ _ _ inner | .deadShrBorrow _ _ inner | .bot inner _ =>
      match inner with
      | none => []
      | some child => child.returnObservations
  | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .resBorrow .. | .cyclicResBorrow .. => []

private def ReturnObservation.At : ReturnObservation → Value → Prop
  | .literal raw, .lit lv | .literal raw, .symbolic _ lv => raw = lv.lit
  | .symbolic s raw, .symbolic t lv => s = t ∧ raw = lv.lit
  | .conditional s b, .ifThenElse t c _ _ => s = t ∧ b = c
  | _, _ => False

private theorem ReturnObservation.mem_head {a : ReturnObservation} {v : Value}
    (ha : a.At v) : a ∈ v.returnObservations := by
  cases v with
  | lit | symbolic | ifThenElse =>
      cases a with
      | literal | symbolic | conditional =>
          simp_all [ReturnObservation.At, Value.returnObservations]
  | var | box | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resLoan | resBorrow
  | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | adt | bot =>
      cases a with
      | literal | symbolic | conditional => cases ha

private theorem returnObservation_prepend {v child : Value} {a : ReturnObservation} {e : PathElem}
    (hc : v.childAt e = some child) (h : ∃ P w, Read child P w ∧ a.At w) :
    ∃ P w, Read v P w ∧ a.At w := by
  obtain ⟨P, w, hr, ha⟩ := h
  exact ⟨e :: P, w, Read.cons_iff.mpr ⟨child, hc, hr⟩, ha⟩

private theorem Value.returnObservations_read {v : Value} {a : ReturnObservation}
    (ha : a ∈ v.returnObservations) : ∃ P w, Read v P w ∧ a.At w := by
  induction hn : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | lit lv =>
          simp only [Value.returnObservations, List.mem_singleton] at ha
          subst a
          exact ⟨[], _, .base rfl rfl, rfl⟩
      | symbolic s lv =>
          simp only [Value.returnObservations, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact ⟨[], _, .base rfl rfl, rfl⟩
          · exact ⟨[], _, .base rfl rfl, rfl, rfl⟩
      | ifThenElse s b child other =>
          simp only [Value.returnObservations, List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact ⟨[], _, .base rfl rfl, rfl, rfl⟩
          · exact returnObservation_prepend (e := .ifThenElse) rfl
              (ih (sizeOf child) (by simp at hn; omega) ha rfl)
      | var name child =>
          exact returnObservation_prepend (e := .var) rfl
            (ih (sizeOf child) (by simp at hn; omega)
              (by simpa only [Value.returnObservations] using ha) rfl)
      | box child | mutBorrow k a₀ α p child =>
          exact returnObservation_prepend (e := .deref) rfl
            (ih (sizeOf child) (by simp at hn; omega)
              (by simpa only [Value.returnObservations] using ha) rfl)
      | cyclicMutBorrow k α p c child =>
          exact returnObservation_prepend (e := .cycle) rfl
            (ih (sizeOf child) (by simp at hn; omega)
              (by simpa only [Value.returnObservations] using ha) rfl)
      | virtualMutLoan a₀ α child f ts | fakeMutLoan α child | shrLoan vis k α child
      | resLoan res k a₀ α p child vis b₀ β f ts
      | activatedResLoan α p c β f child | activatedResBorrow α p β f child
      | cyclicResLoan vis k b₀ β f ts child =>
          exact returnObservation_prepend (e := .loan) rfl
            (ih (sizeOf child) (by simp at hn; omega)
              (by simpa only [Value.returnObservations] using ha) rfl)
      | deadMutBorrow α p c inner | deadShrBorrow α τ inner | bot inner τ =>
          cases inner with
          | none => simp only [Value.returnObservations, List.not_mem_nil] at ha
          | some child =>
              exact returnObservation_prepend (e := .bot) rfl
                (ih (sizeOf child) (by simp at hn; omega)
                  (by simpa only [Value.returnObservations] using ha) rfl)
      | tuple vs | adt T c cons as ts vs =>
          simp only [Value.returnObservations, List.mem_flatMap] at ha
          obtain ⟨child, hm, ha⟩ := ha
          have hs := List.sizeOf_lt_of_mem hm
          obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
          apply returnObservation_prepend (e := .field i)
          · simpa only [Value.childAt, he] using List.getElem?_eq_getElem hi
          · exact ih (sizeOf child) (by simp at hn; omega) ha rfl
      | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow =>
          simp only [Value.returnObservations, List.not_mem_nil] at ha

private theorem Read.returnObservations {v w : Value} {P : PathElems}
    (hr : Read v P w) : w.returnObservations ⊆ v.returnObservations := by
  induction hr with
  | base hp hw => subst_vars; exact List.Subset.refl _
  | var hv hp hi ih | derefBox hv hp hi ih | derefMutBorrow hv hp hi ih
  | deadMutBorrow hv hp hi ih | deadShrBorrow hv hp hi ih | cyclicMutBorrow hv hp hi ih
  | virtualMutLoan hv hp hi ih | fakeMutLoan hv hp hi ih | bot hv hp hi ih | shrLoan hv hp hi ih
  | resLoan hv hp hi ih | activatedResLoan hv hp hi ih | activatedResBorrow hv hp hi ih
  | cyclicResLoan hv hp hi ih =>
      subst_vars
      simpa only [Value.returnObservations] using ih
  | ifThenElse hv hp hi ih =>
      subst_vars
      simp only [Value.returnObservations]
      intro a ha
      exact List.mem_cons_of_mem _ (ih ha)
  | fieldTuple hv hg hp hi ih | fieldAdt hv hg hp hi ih =>
      subst_vars
      simp only [Value.returnObservations]
      intro a ha
      exact List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hg, ih ha⟩

/-- The auxiliary list records exactly physical reads, never embedded annotations. -/
private theorem Value.returnObservations_iff {v : Value} {a : ReturnObservation} :
    a ∈ v.returnObservations ↔ ∃ P w, Read v P w ∧ a.At w :=
  ⟨Value.returnObservations_read, fun ⟨P, w, hr, ha⟩ =>
    (Read.returnObservations (v := v) (w := w) (P := P) hr) (ReturnObservation.mem_head ha)⟩

private theorem Subtype.returnObservations {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v w : Value}
    (h : Subtype D Δ Γ Α Λ v w) : w.returnObservations ⊆ v.returnObservations := by
  apply Subtype.rec (t := h)
    (motive_1 := fun _ _ v w _ => w.returnObservations ⊆ v.returnObservations)
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intros; subst_vars
    exact List.Subset.refl _
  case transRule =>
    intro Α Λ v mid w hs ht ihs iht a ha
    exact ihs (iht ha)
  case literalValue | cyclicMutBorrow | shrBorrow | mutLoan | cyclicMutLoan | resBorrow
    | cyclicResBorrow | cyclicResLoan | botBotEmpty | mutBorrowDeadRight | shrBorrowDeadRight
    | activatedResBorrowRight | activatedResLoanRight =>
    intros; subst_vars
    simpa only [Value.returnObservations] using List.Subset.refl _
  case deadMutBorrow =>
    intro Α Λ v w α β p p' c c' inner hv hw hg hp hc
    subst_vars
    cases inner with
    | none | some => simp only [Value.returnObservations, List.Subset.refl]
  case deadShrBorrow =>
    intro Α Λ v w α β t t' inner hv hw hg ht
    subst_vars
    cases inner with
    | none | some => simp only [Value.returnObservations, List.Subset.refl]
  case mutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | box | bot | botBotValue
    | virtualMutLoanRight | fakeMutLoanRight | shrLoanRight | activatedResBorrow
    | activatedResLoan | resLoan | fakeMutLoanDeadLeft | shrLoanDeadLeft
    | activatedResBorrowLeft | activatedResLoanLeft =>
    intros; subst_vars
    simp only [Value.returnObservations]
    assumption
  case virtualMutLoanDeadLeft =>
    intro Α Λ v w inner a₀ α f fs vl hv hd hlen hstart hend hsteps htypes ih
    subst hv
    have chain (k : Nat) (hk : k < vl.length) :
        vl[k].returnObservations ⊆ vl[0].returnObservations := by
      induction k with
      | zero => exact List.Subset.refl _
      | succ k ihk =>
          intro a ha
          exact ihk (by omega) (ih k (by omega) ha)
    simpa only [Value.returnObservations, hstart, hend] using
      chain (f :: fs).length (by omega)
  case tuple =>
    intro Α Λ v w vs ws hv hw hlen hi ih
    subst_vars
    simp only [Value.returnObservations]
    intro a ha
    obtain ⟨child, hm, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem (by omega), ih i (by omega) ha⟩
  case adt =>
    intros; subst_vars
    rename_i ih
    simp only [Value.returnObservations]
    intro a ha
    obtain ⟨child, hm, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem (by omega), ih i (by omega) ha⟩
  case symbolicElim =>
    intros; subst_vars
    simp only [Value.returnObservations]
    intro a ha
    exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ha))
  case symbolicSubtype =>
    intros; subst_vars
    rename_i ih
    simp only [Value.returnObservations] at ih ⊢
    have he := ih (List.mem_singleton_self _)
    simp only [List.mem_singleton, ReturnObservation.literal.injEq] at he
    simp only [he, List.Subset.refl]
  case ifThenElse =>
    intros; subst_vars
    rename_i ih
    simp only [Value.returnObservations]
    exact List.cons_subset_cons _ ih
  case ifThenElseElim =>
    intros; subst_vars
    rename_i ih
    simp only [Value.returnObservations]
    intro a ha
    exact List.mem_cons_of_mem _ (ih ha)
  case var | lit | deadMutBorrow | mutLoan | cyclicMutLoan | cyclicMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
    | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
    | box | bot | tuple | mutBorrow | adt | symbolic | ifThenElse =>
    intros
    trivial

private theorem SubtypeSteps.returnObservations {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : SubtypeSteps D Δ Γ v w) :
    w.returnObservations ⊆ v.returnObservations := by
  induction h with
  | refl => exact List.Subset.refl _
  | step hs => exact hs.returnObservations
  | trans hs ht ihs iht => exact fun _ ha => ihs (iht ha)

private theorem Write.returnObservation_head {v w new : Value} {P : PathElems}
    (h : Write v P new w) (hn : P ≠ []) {a : ReturnObservation}
    (ha : a.At w) : a.At v := by
  cases h with
  | base hp hw => exact (hn hp).elim
  | ifThenElse hv hp hw hi =>
      subst_vars
      cases a with
      | literal | symbolic => simp only [ReturnObservation.At] at ha
      | conditional => simpa only [ReturnObservation.At] using ha
  | var hv hp hw hi | derefBox hv hp hw hi | derefMutBorrow hv hp hw hi
  | deadMutBorrow hv hp hw hi | deadShrBorrow hv hp hw hi | cyclicMutBorrow hv hp hw hi
  | virtualMutLoan hv hp hw hi | fakeMutLoan hv hp hw hi | shrLoan hv hp hw hi
  | resLoan hv hp hw hi | activatedResLoan hv hp hw hi | activatedResBorrow hv hp hw hi
  | cyclicResLoan hv hp hw hi | bot hv hp hw hi
  | fieldTuple hv hg hp hw hi | fieldAdt hv hg hp hw hi =>
      subst_vars
      cases a with
      | literal | symbolic | conditional => cases ha

private theorem EnvWrite.returnObservation_origin {Ω₀ Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω')
    (hold : ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω ρ v → a.At v →
      ∃ σ w, EnvRead Ω₀ σ w ∧ a.At w)
    (hnew : ∀ a ∈ new.returnObservations, ∃ σ w, EnvRead Ω₀ σ w ∧ a.At w) :
    ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω' ρ v → a.At v → ∃ σ w, EnvRead Ω₀ σ w ∧ a.At w := by
  intro ρ v a hr ha
  rcases hw.read_cases hr with ⟨hp, hs⟩ | ⟨Q, he, hi⟩ | ⟨Q, he, hn, old, hs, hi⟩
  · exact hold hs ha
  · exact hnew a (hi.returnObservations (ReturnObservation.mem_head ha))
  · exact hold hs (hi.returnObservation_head hn ha)

private theorem ReturnObservation.symbolic_at {s : SymbolId} {raw : BC.Literal.Val} {v : Value}
    (h : (ReturnObservation.symbolic s raw).At v) :
    ∃ lv, v = .symbolic s lv ∧ raw = lv.lit := by
  cases v with
  | symbolic t lv =>
      obtain ⟨rfl, he⟩ := h
      exact ⟨lv, rfl, he⟩
  | lit | ifThenElse | var | box | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | adt | bot => cases h

private theorem ReturnObservation.conditional_at {s : SymbolId} {b : Bool} {v : Value}
    (h : (ReturnObservation.conditional s b).At v) :
    ∃ child other, v = .ifThenElse s b child other := by
  cases v with
  | ifThenElse t c child other =>
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨child, other, rfl⟩
  | lit | symbolic | var | box | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | adt | bot => cases h

/-- Resurrected from the deleted `TransformGiveBackAcyclic.lean`: a give-back
    creates no shared borrow, so it cannot create a *hard* one either. -/
private theorem Env.giveBack_noHardShrBorrow {Δ : TyVarCtx}
    {Γ' : BC.LftCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime} {α_b β : Option Lifetime}
    {τ_p τ_c : BC.Value} {source target : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (hnosb : Ω.NoHardShrBorrow Γ') :
    Ω₂.NoHardShrBorrow Γ' := by
  intro π ℓ P γ₀ σ₀ γ σ hread
  obtain ⟨π₀, δ, θ, hsource, _, _, _⟩ :=
    Env.giveBack_shrBorrowOrigin hborrow hwrite_b hwrite_l hlinks hread
  exact hnosb hsource

structure Env.GiveBackLocalPreserves
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) : Prop where
  bindingsWf :
    ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true
  endable : Endable D Δ (Γ.killSet Alpha) Ω
  anonDroppable :
    Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω

/-- Inversion of `Forgettable-MutableLoan` at a concrete mutable loan. -/
private theorem Forgettable.mutLoan_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ Γ Α inside (.mutLoan vis ℓ α₀ α τ_f τs)) :
    BC.Forgettable D Δ.toBC Γ Α inside
      (.mutLoan (some α) (latestFuture τ_f τs)) := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv => cases hv
  | mutLoan htarget hbc =>
      injection htarget with _ _ _ hα hτf hτs
      subst hα
      subst hτf
      subst hτs
      exact hbc
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hlenα hlenτ hidx hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget

/-- Inversion of BC's `Forgettable-MutableLoan`. -/
private theorem BC.Forgettable.mutLoan_inv {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option Lifetime} {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside (.mutLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ ∧ (inside = true ∨ BC.LftDead Γ β) := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv => cases hv
  | mutLoan htarget hinner hallow =>
      injection htarget with hβ hτ
      subst hβ
      subst hτ
      exact ⟨hinner, hallow⟩
  | var htarget hconstraint => simp at htarget
  | box htarget hinner => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | lit htarget => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | shrLoan htarget hinner hallow => simp at htarget
  | adt htarget hd hlenα hlenτ hlft hvars => simp at htarget
  | cons htarget hlenα hlenτ hn hlenυ hfields => simp at htarget
  | struct htarget hlenα hlenτ hone hfields hfieldsF => simp at htarget
  | bot htarget => simp at htarget

private theorem Env.ReorgInvariant.preserve_giveBack_local_dead {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
    {current restored : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p current))
    (hloan : EnvRead Ω π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hα₀ : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hαPending : BC.LftDead (Γ.killSet Alpha) α)
    (htoCurrent : current.toBC = τ_c)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    (htoRestored :
      restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt π_l) true)
    (hrestoredEndable :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hα_l : BC.LftLe (Γ.killSet Alpha) α'_l (some α_l))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α'_l restored else restored) Ω₂) :
    (∀ p ∈ Ω₁.bindings,
      p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true) ∧
    Env.GiveBackLocalPreserves D Δ Γ Alpha Ω₂ ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (Value.deadMutBorrow none τ_p τ_c none).toBC
      (Value.mutBorrow ℓ α₀ α τ_p current).toBC ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (if vis then Value.fakeMutLoan α'_l restored else restored).toBC
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
  have hborrowWf :=
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow
  have hcurrentCompat :
      BC.Compat D current.toBC τ_p := hborrowWf.2.1
  have hpromiseCompat :
      BC.Compat D τ_p τ_c := by
    rw [← htoCurrent]
    exact hcurrentCompat.symm
  have hdeadWf : ∀ {Α : BC.LftSet},
      (Value.deadMutBorrow none τ_p τ_c none).WellFormed
        D Δ (Γ.killSet Alpha) Α true :=
    ⟨hpromiseCompat, .empty, hborrowWf.2.2.2,
      htoCurrent ▸ hborrowWf.2.2.1.toBC⟩
  have hdeadEnd :
      (Value.mutBorrow ℓ α₀ α τ_p current).Endable D Δ (Γ.killSet Alpha) →
      (Value.deadMutBorrow none τ_p τ_c none).Endable
        D Δ (Γ.killSet Alpha) := by
    /- A dead mutable borrow records the endability of its BC projection
       `mut_borrow ∅ τ_p τ_c`: the give-back is the borrow's own (its lifetime is
       pending), and the recursive half is the retained value's endability read
       through `Value.Endable.toBC`. -/
    intro hborrowEnd
    simp only [Value.Endable, BC.Value.Endable] at hborrowEnd ⊢
    refine ⟨fun _ => ?_, ?_⟩
    · rw [← htoCurrent]
      exact hborrowEnd.1 hαPending
    · exact htoCurrent ▸ hborrowEnd.2.toBC hborrowWf.2.2.1
  have hborrowBack :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (Value.deadMutBorrow none τ_p τ_c none).toBC
        (Value.mutBorrow ℓ α₀ α τ_p current).toBC := by
    simp only [Value.toBC]
    rw [htoCurrent]
    exact .mutBorrow rfl rfl (.deadLe hαPending)
      (.refl rfl) (.refl rfl)
  have hlocal₁ :=
    hwrite_b.endWrite_preserves hinv.wellFormed.declsWf
      hinv.wellFormed.bindingsWf
      hinv.endable
      hinv.anonDroppable
      hborrow hdeadWf
      hdeadEnd
      (by
        intro hfrozen
        simp only [Value.Frozen] at hfrozen
        exact (hα₀.not_live ((Γ.killSet Alpha).frozenLive hfrozen.1)).elim)
      hborrowBack
  have hloan₁ : EnvRead Ω₁ π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
    (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
  /- The borrow write is at a path disjoint from the loan's, so it does not
     move the loan position's descent index: the index `restore_mutBorrow_at`
     computed in `Ω` is the one the loan write asks about in `Ω₁`. -/
  have halpha : Ω₁.alphaAt π_l = Ω.alphaAt π_l :=
    Env.alphaAt_write_disjoint hwrite_b hdisj.symm
  have hfakeWf :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).WellFormed
        D Δ (Γ.killSet Alpha) (Ω₁.alphaAt π_l) true →
      (if vis then Value.fakeMutLoan α'_l restored else restored).WellFormed
        D Δ (Γ.killSet Alpha) (Ω₁.alphaAt π_l) true := by
    intro _
    rw [halpha]
    cases vis with
    | true => exact hrestoredWf
    | false => exact hrestoredWf
  have hfakeEnd :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ (Γ.killSet Alpha) →
      (if vis then Value.fakeMutLoan α'_l restored else restored).Endable
        D Δ (Γ.killSet Alpha) := by
    intro hold
    cases vis with
    | true =>
        show (Value.fakeMutLoan α'_l restored).Endable D Δ (Γ.killSet Alpha)
        simpa only [Value.Endable] using hrestoredEndable hold
    | false =>
        exact hrestoredEndable hold
  have hloanBack :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
        (if vis then Value.fakeMutLoan α'_l restored else restored).toBC
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
    cases vis with
    | true =>
        show BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
          (Value.fakeMutLoan α'_l restored).toBC _
        simp only [Value.toBC]
        rw [htoRestored]
        exact .mutLoan rfl rfl hα_l (.refl rfl)
    | false =>
        /- `toBC`'s hidden-ML case: the loan has vanished from the BC view, and
           `ReorgEnd-MutableBorrow-Kill` writes back the bare restored value,
           whose BC image is exactly the loan's own latest future view. -/
        show BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ restored.toBC _
        simp only [Value.toBC]
        rw [htoRestored]
        exact .refl rfl
  have hloanFrozen :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Frozen (Γ.killSet Alpha) →
      (if vis then Value.fakeMutLoan α'_l restored else restored).Frozen
        (Γ.killSet Alpha) := by
    intro hfrozen
    simp only [Value.Frozen] at hfrozen
    exact (hα₀.not_live ((Γ.killSet Alpha).frozenLive hfrozen.1)).elim
  have hborrowFrozen :
      (Value.mutBorrow ℓ α₀ α τ_p current).Frozen (Γ.killSet Alpha) →
      (Value.deadMutBorrow none τ_p τ_c none).Frozen (Γ.killSet Alpha) := by
    intro hfrozen
    simp only [Value.Frozen] at hfrozen
    exact (hα₀.not_live ((Γ.killSet Alpha).frozenLive hfrozen.1)).elim
  /- **The give-back's forgettability obligation.** The restored value is only
     well formed at the loan position's descent index, so a transport at an
     unrelated index `Α'` needs `ForgetSide`. All three of its disjuncts are
     usable here: at `inside = true` the forgettability index is inert; the
     source loan is *not* frozen, since its initial lifetime is target-dead;
     and the remaining disjunct is
     literally `Value.WellFormed.change_alpha`'s premise at
     `allowDead = true`. -/
  have hloanForget : ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Ω₁.alphaAt π_l) Α' inside
        (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      Forgettable D Δ (Γ.killSet Alpha) Α' inside
        (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      Forgettable D Δ (Γ.killSet Alpha) Α' inside
        (if vis then Value.fakeMutLoan α'_l restored else restored) := by
    intro Α' inside hside hf
    obtain ⟨hbcInner, hallow⟩ :=
      BC.Forgettable.mutLoan_inv (Forgettable.mutLoan_inv hf)
    have hrestoredForget :
        Forgettable D Δ (Γ.killSet Alpha) Α' inside restored := by
      rcases hside with hins | hfrozen | hretarget
      · subst hins
        have h₀ :
            Forgettable D Δ (Γ.killSet Alpha) (Ω.alphaAt π_l) true restored :=
          transportForgettableBackward hinv.wellFormed.declsWf hrestoredWf
            htoRestored hbcInner.change_alpha_inside
        exact h₀.change_alpha (fun _ _ => Or.inl rfl)
      · simp only [Value.Frozen] at hfrozen
        exact (hα₀.not_live ((Γ.killSet Alpha).frozenLive hfrozen.1)).elim
      · rw [halpha] at hretarget
        exact transportForgettableBackward hinv.wellFormed.declsWf
          (hrestoredWf.change_alpha
            (fun β hβ => hretarget β hβ))
          htoRestored hbcInner
    have hallow' : inside = true ∨ BC.LftDead (Γ.killSet Alpha) α'_l :=
      hallow.imp id (fun h => h.leDead hα_l)
    cases vis with
    | true => exact .fakeMutLoan rfl hallow' hrestoredForget
    | false => exact hrestoredForget
  have hlocal₂ :=
    hwrite_l.endWrite_preserves_transport_side
      hinv.wellFormed.declsWf
      hlocal₁.bindingsWf hlocal₁.endable
      hlocal₁.anonDroppable hloan₁
      (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        exact hfakeWf) hloanForget hfakeEnd hloanFrozen
      hloanBack
  exact ⟨hlocal₁.bindingsWf,
    ⟨hlocal₂.bindingsWf, hlocal₂.endable,
      hlocal₂.anonDroppable⟩,
    hborrowBack, hloanBack⟩

/-- Seed-specialized local preservation, retaining the original finite
    pending-field condition independently of target-context scheduling. -/
private theorem Env.ReorgInvariant.preserve_giveBack_local {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
    {current restored : Value}
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p current))
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hα₀ : α₀ ∈ Alpha)
    (hαPending : α = none ∨ ∃ β ∈ Alpha, α = some β)
    (htoCurrent : current.toBC = τ_c)
    (hwrite_b : EnvWrite Ω π_b (.deadMutBorrow none τ_p τ_c none) Ω₁)
    (htoRestored : restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt π_l) true)
    (hrestoredEndable :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hα_l : BC.LftLe (Γ.killSet Alpha) α'_l (some α_l))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α'_l restored else restored) Ω₂) :
    (∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true) ∧
    Env.GiveBackLocalPreserves D Δ Γ Alpha Ω₂ ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (Value.deadMutBorrow none τ_p τ_c none).toBC
      (Value.mutBorrow ℓ α₀ α τ_p current).toBC ∧
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
      (if vis then Value.fakeMutLoan α'_l restored else restored).toBC
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
  have hdead : BC.LftDead (Γ.killSet Alpha) α := by
    rcases hαPending with rfl | ⟨β, hβ, rfl⟩
    · exact .empty
    · exact BC.LftCtx.dead_killSet hβ
  exact hinv.preserve_giveBack_local_dead hborrow hloan hdisj
    (BC.LftCtx.dead_killSet hα₀) hdead htoCurrent hwrite_b htoRestored
    hrestoredWf hrestoredEndable hα_l hwrite_l

theorem Env.ReorgInvariant.preserve_giveBack_dead {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
    {current restored : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p current))
    (hloan : EnvRead Ω π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hα₀ : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hαPending : BC.LftDead (Γ.killSet Alpha) α)
    (htoCurrent : current.toBC = τ_c)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    (hsequence : subtypedValSequence D Δ
      (Γ.killSet Alpha) (Ω.alphaAt π_l) Ω.loanSet current
      (τ_f :: τs) restored)
    (htoRestored :
      restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt π_l) true)
    (hrestoredEndable :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hlinks : SequenceLinks D Δ
      (Γ.killSet Alpha) Ω.loanSet current restored)
    (hα_l :
      BC.LftLe (Γ.killSet Alpha) α'_l (some α_l))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α'_l restored else restored) Ω₂)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂)
    (hend₂ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω₂ ∧
      Ω₂.NoHardShrBorrow (Γ.killSet Alpha) := by
  obtain ⟨hbindings₁, hlocal₂, hdata_b, hdata_l⟩ :=
    hinv.preserve_giveBack_local_dead hborrow hloan hdisj hα₀ hαPending
      htoCurrent hwrite_b htoRestored hrestoredWf
      hrestoredEndable hα_l hwrite_l
  /- Neither write can touch an outer frame: both initial anchors are
     target-dead, whereas endability keeps every source-frozen name live.
     See `doc/Proofs/llbca.typ`, § Environments. -/
  have hfrozen₁ : Env.OuterFramesFrozen Γ Ω₁ :=
    hinv.outerFrozen.envWrite hborrow hwrite_b
      (fun hold => (hα₀.not_live (hinv.group.frozen_live hold.1)).elim)
  have hloanRead₁ : EnvRead Ω₁ π_l
      (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
    (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
  have hfrozen₂ : Env.OuterFramesFrozen Γ Ω₂ :=
    hfrozen₁.envWrite hloanRead₁ hwrite_l
      (fun hold => (hα₀.not_live (hinv.group.frozen_live hold.1)).elim)
  have hsourceWf :=
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow
  have hloanWf :=
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan
  have hdeadWf : ∀ {Α : BC.LftSet},
      (Value.deadMutBorrow none τ_p τ_c none).WellFormed
        D Δ (Γ.killSet Alpha) Α true := by
    intro Α
    have hcurrentCompat :
        BC.Compat D current.toBC τ_p := hsourceWf.2.1
    have hpromiseCompat : BC.Compat D τ_p τ_c := by
      rw [← htoCurrent]
      exact hcurrentCompat.symm
    exact ⟨hpromiseCompat, .empty, hsourceWf.2.2.2,
      htoCurrent ▸ hsourceWf.2.2.1.toBC⟩
  have hborrowShared :=
    Value.SharedTransform.returnMutBorrow hinv.wellFormed.declsWf
      hα₀
      htoCurrent hsourceWf hdeadWf
  have hloanShared :=
    Value.SharedTransform.returnMutLoan (β := α'_l) (vis_l := vis)
      hinv.wellFormed.declsWf
      hloanWf (hsourceWf.2.2.1.mono_alpha (Finset.empty_subset _)) hrestoredWf
      hsequence htoRestored
  have htargetRootWf_b : ∀ {root out : Value},
      Ω.lookup π_b.pos = some root →
      Write root π_b.projs
        (.deadMutBorrow none τ_p τ_c none) out →
      ∃ Α : BC.LftSet, out.WellFormed D Δ (Γ.killSet Alpha) Α true := by
    intro root out hlook hwrite
    have hgenerated :
        EnvWrite Ω π_b
          (.deadMutBorrow none τ_p τ_c none)
          (Ω.update π_b.pos out) :=
      .base hlook hwrite rfl
    have henv : Ω.update π_b.pos out = Ω₁ :=
      EnvWrite.det hgenerated hwrite_b
    have hreadOut : EnvRead Ω₁ ⟨π_b.pos, []⟩ out := by
      rw [← henv]
      exact EnvRead.base (π := ⟨π_b.pos, []⟩)
        (Env.lookup_update_self hlook)
        (.base rfl rfl)
    exact ⟨_, Env.wellFormed_read_at hbindings₁ hreadOut⟩
  have htargetRootWf_l : ∀ {root out : Value},
      Ω₁.lookup π_l.pos = some root →
      Write root π_l.projs
        (if vis then Value.fakeMutLoan α'_l restored else restored) out →
      ∃ Α : BC.LftSet, out.WellFormed D Δ (Γ.killSet Alpha) Α true := by
    intro root out hlook hwrite
    have hgenerated :
        EnvWrite Ω₁ π_l
          (if vis then Value.fakeMutLoan α'_l restored else restored)
          (Ω₁.update π_l.pos out) :=
      .base hlook hwrite rfl
    have henv : Ω₁.update π_l.pos out = Ω₂ :=
      EnvWrite.det hgenerated hwrite_l
    have hreadOut : EnvRead Ω₂ ⟨π_l.pos, []⟩ out := by
      rw [← henv]
      exact EnvRead.base (π := ⟨π_l.pos, []⟩)
        (Env.lookup_update_self hlook)
        (.base rfl rfl)
    exact ⟨_, Env.wellFormed_read_at hlocal₂.bindingsWf hreadOut⟩
  have hsharedTransform :=
    Env.SharedTransform.giveBack
      hinv.wellFormed hbindings₁
      hborrow hloan hdisj hwrite_b hwrite_l
      hborrowShared hloanShared hlinks
      htargetRootWf_b htargetRootWf_l
  have hshrLive : ∀ {π π' : Path} {k : LoanId} {P : Projs}
      {γ₀ : Lifetime} {σ₀ : BC.Value}
      {γ γ' : Option Lifetime} {σ σ' : BC.Value},
      EnvRead Ω π (.shrBorrow k P γ₀ σ₀ γ σ) →
      EnvRead Ω₂ π' (.shrBorrow k P γ₀ σ₀ γ' σ') →
      BC.LftLive (Γ.killSet Alpha) γ₀ := by
    intro π π' k P γ₀ σ₀ γ γ' σ σ' hread hread'
    exact hnosb hread
  have hsourceSharedUnique : current.SharedLoanUnique := by
    intro Q Q' visQ visQ' k γ γ' inner inner' hread hread'
    have hpath :=
      hinv.wellFormed.slUnique
        (hborrow.append (.derefMutBorrow rfl rfl hread))
        (hborrow.append (.derefMutBorrow rfl rfl hread'))
    have hp := congrArg Path.projs hpath
    have hp' := List.append_cancel_left (as := π_b.projs) hp
    exact List.cons.inj hp' |>.2
  have htargetSharedUnique : restored.SharedLoanUnique :=
    hsequence.sharedLoanUnique hsourceSharedUnique
  have hreserved := Env.returnReservedTransport (edge := .deref)
    hborrow hloan rfl (fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    rfl (fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    hdisj hwrite_b hwrite_l hdata_b hdata_l
    (hlinks.returned_reservedRecords vis α'_l)
  have hreservedPairs := hreserved.reservedPairs hinv.wellFormed.reservedPairs
  have firstOrigin : ∀ {π v} {a : ReturnObservation}, EnvRead Ω₁ π v → a.At v →
      ∃ ρ w, EnvRead Ω ρ w ∧ a.At w := by
    apply hwrite_b.returnObservation_origin
    · intro π v a hr ha
      exact ⟨π, v, hr, ha⟩
    · intro a ha
      simp only [Value.returnObservations, List.not_mem_nil] at ha
  have returnedOrigin : ∀ a ∈
      (if vis then Value.fakeMutLoan α'_l restored else restored).returnObservations,
      ∃ ρ w, EnvRead Ω ρ w ∧ a.At w := by
    intro a ha
    have hret : a ∈ restored.returnObservations := by
      cases vis with
      | false => simpa only [Bool.false_eq_true, if_false] using ha
      | true => simpa only [if_true, Value.returnObservations] using ha
    have hcur := hsequence.subtypeSteps.returnObservations hret
    obtain ⟨Q, w, hr, hw⟩ := Value.returnObservations_read hcur
    exact ⟨π_b ++ (.deref :: Q), w, hborrow.append (.derefMutBorrow rfl rfl hr), hw⟩
  have finalOrigin : ∀ {π v} {a : ReturnObservation}, EnvRead Ω₂ π v → a.At v →
      ∃ ρ w, EnvRead Ω ρ w ∧ a.At w :=
    hwrite_l.returnObservation_origin firstOrigin returnedOrigin
  have hwf₂ : Env.WellFormed D Δ (Γ.killSet Alpha) Ω₂ true := {
    declsWf := hinv.wellFormed.declsWf
    tyVarsWf := hinv.wellFormed.tyVarsWf
    bindingsWf := hlocal₂.bindingsWf
    symbolicAgreement := by
      intro π π' s lv lv' hr hr'
      obtain ⟨ρ, w, hs, ha⟩ := finalOrigin hr (a := .symbolic s lv.lit) ⟨rfl, rfl⟩
      obtain ⟨ρ', w', hs', ha'⟩ := finalOrigin hr' (a := .symbolic s lv'.lit) ⟨rfl, rfl⟩
      obtain ⟨lv₀, rfl, he⟩ := ReturnObservation.symbolic_at ha
      obtain ⟨lv₁, rfl, he'⟩ := ReturnObservation.symbolic_at ha'
      exact he.trans ((hinv.wellFormed.symbolicAgreement hs hs').trans he'.symm)
    symbolicConditionalAgreement := by
      intro π π' s lv b child other hr hr'
      obtain ⟨ρ, w, hs, ha⟩ := finalOrigin hr (a := .symbolic s lv.lit) ⟨rfl, rfl⟩
      obtain ⟨ρ', w', hs', ha'⟩ := finalOrigin hr' (a := .conditional s b) ⟨rfl, rfl⟩
      obtain ⟨lv₀, rfl, he⟩ := ReturnObservation.symbolic_at ha
      obtain ⟨child₀, other₀, rfl⟩ := ReturnObservation.conditional_at ha'
      exact he.trans (hinv.wellFormed.symbolicConditionalAgreement hs hs')
    rlToRb := hreservedPairs.rlToRb
    rbToRl := hreservedPairs.rbToRl
    crlToCrb := hreservedPairs.crlToCrb
    crbToCrl := hreservedPairs.crbToCrl
    mlToMb := Env.giveBack_mlToMb
      hinv.wellFormed
      hborrow hloan hdisj hwrite_b hwrite_l hlinks
    mbToMl := Env.giveBack_mbToMl
      hinv.wellFormed
      hborrow hloan hdisj hwrite_b hwrite_l hlinks
    cmlToCmb := Env.giveBack_cmlToCmb
      hinv.wellFormed.declsWf hinv.wellFormed
      hbindings₁
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks
    cmbToCml := Env.giveBack_cmbToCml
      hinv.wellFormed.declsWf hinv.wellFormed
      hbindings₁
      hborrow hloan hdisj hwrite_b hdata_b hwrite_l hdata_l hlinks
    loanUnique := Env.giveBack_loanUnique
      hinv.wellFormed Finset.Subset.rfl hborrow hdisj
      hwrite_b hwrite_l hlinks htargetSharedUnique
    borrowUnique := Env.giveBack_borrowUnique
      hinv.wellFormed hborrow hdisj
      hwrite_b hwrite_l hlinks
    sbToSl := hsharedTransform.sbToSl
      hinv.wellFormed hshrLive
  }
  have hnosb₂ : Ω₂.NoHardShrBorrow (Γ.killSet Alpha) :=
    Env.giveBack_noHardShrBorrow (Γ' := Γ.killSet Alpha)
      hborrow hwrite_b hwrite_l hlinks hnosb
  have hborrowCur : π_b.pos < Ω.curFrame.bindings.length := by
    by_contra hout
    have hfrozen := Env.frozenLifetimes_of_envRead_not_curFrame
      hinv.outerFrozen hborrow hout
    exact hα₀.not_live (hinv.group.frozen_live hfrozen.1)
  have hloanCur : π_l.pos < Ω.curFrame.bindings.length := by
    by_contra hout
    have hfrozen := Env.frozenLifetimes_of_envRead_not_curFrame
      hinv.outerFrozen hloan hout
    exact hα₀.not_live (hinv.group.frozen_live hfrozen.1)
  have hpairs₂ : Env.CyclicPairsSameFrame Ω₂ :=
    Env.CyclicPairsSameFrame.envWrite₂
      hinv.cyclicPairsSameFrame hinv.wellFormed hwf₂ hwrite_b hwrite_l
      (Or.inl ⟨hborrowCur, hloanCur⟩)
  exact ⟨⟨hinv.group, hlocal₂.endable,
    hvalid₂, hfrozen₂, ⟨Ω₂.toBC, rfl, hend₂⟩,
    hwf₂, hlocal₂.anonDroppable, hpairs₂,
    Env.CyclicResPairsUnderVar.transfer_two_writes hinv.cyclicResPairsUnderVar hinv.wellFormed hwf₂
      hborrow hwrite_b ((hwrite_b.read_disjoint hdisj.symm).mpr hloan) hwrite_l
      (hinv.wellFormed.envRead_no_var_of_not_frozen hborrow
        (fun hf => hα₀.not_live ((Γ.killSet Alpha).frozenLive hf.1)))
      (hinv.wellFormed.envRead_no_var_of_not_frozen hloan
        (fun hf => hα₀.not_live ((Γ.killSet Alpha).frozenLive hf.1)))
      (by simp only [Call.varPayloads]) (by simp only [Call.varPayloads])
      (by cases vis with
          | false | true => simpa only [Bool.false_eq_true, ↓reduceIte, Call.varPayloads]
              using Call.sequence_varPayloads hsequence),
    Env.BorrowDepAcyclic.giveBack hinv.borrowDepAcyclic hborrow rfl hloan rfl hdisj.symm
      hwrite_b hsequence hwrite_l⟩,
    hnosb₂⟩

/-- The original seed-specialized give-back contract. The target-death entry
    point additionally handles cascaded predecessors without seed membership. -/
theorem Env.ReorgInvariant.preserve_giveBack {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω₂ : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
    {current restored : Value}
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p current))
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hdisj : Path.Disjoint π_l π_b)
    (hα₀ : α₀ ∈ Alpha)
    (hαPending : α = none ∨ ∃ β ∈ Alpha, α = some β)
    (htoCurrent : current.toBC = τ_c)
    (hwrite_b : EnvWrite Ω π_b (.deadMutBorrow none τ_p τ_c none) Ω₁)
    (hsequence : subtypedValSequence D Δ
      (Γ.killSet Alpha) (Ω.alphaAt π_l) Ω.loanSet current
      (τ_f :: τs) restored)
    (htoRestored : restored.toBC = latestFuture τ_f τs)
    (hrestoredWf :
      restored.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt π_l) true)
    (hrestoredEndable :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
      restored.Endable D Δ (Γ.killSet Alpha))
    (hlinks : SequenceLinks D Δ (Γ.killSet Alpha) Ω.loanSet current restored)
    (hα_l : BC.LftLe (Γ.killSet Alpha) α'_l (some α_l))
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis then Value.fakeMutLoan α'_l restored else restored) Ω₂)
    (hvalid₂ : Env.AllValidLifetimes Γ Ω₂)
    (hend₂ : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω₂ ∧
      Ω₂.NoHardShrBorrow (Γ.killSet Alpha) := by
  have hdead : BC.LftDead (Γ.killSet Alpha) α := by
    rcases hαPending with rfl | ⟨β, hβ, rfl⟩
    · exact .empty
    · exact BC.LftCtx.dead_killSet hβ
  exact hinv.preserve_giveBack_dead hnosb hborrow hloan hdisj
    (BC.LftCtx.dead_killSet hα₀) hdead htoCurrent hwrite_b hsequence
    htoRestored hrestoredWf hrestoredEndable hlinks hα_l hwrite_l hvalid₂ hend₂

end BorrowCheck.LLBCA

end
