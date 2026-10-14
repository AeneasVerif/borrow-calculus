/-
  BorrowCheck.BC.Proofs.LftMapTransport — transporting forgettability and
  moveability along arbitrary lifetime maps.

  The LLBCα function-pointer well-formedness requires the move and forget
  clauses of the callee for the type arguments in which `∅` is replaced with a
  fresh lifetime (`doc/Proofs/llbca.typ`, § Function pointers). Preserving that
  condition renames lifetimes outside the layout annotations of a type, while
  the layout annotations follow a different map. This file provides the
  BC-level ingredients:

  * `Value.LftsSat P τ`: every lifetime of `τ` outside its layout annotations
    satisfies `P`;
  * `killRel_mapOpt`: two lifetime images of `τ` which agree (up to `killOpt`)
    outside the layout annotations are related by `KillRel`;
  * `Value.isMoveable_mapOpt_transport`: moveability only depends on which
    lifetimes outside the layout annotations are `∅`;
  * `Forgettable.mapLive`: forgettability of a type whose lifetimes are all
    live is transported by any lifetime map preserving the constraints.
-/
module

public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.BC.Proofs.Callable

@[expose] public section

namespace BorrowCheck.BC

mutual
/-- Every lifetime occurring in `τ` outside its layout annotations (the type
    carried by a bottom, the type arguments of a constructor application)
    satisfies `P`. The positions are those of `Value.AllValidLifetimes`.
    Proof-only. -/
def Value.LftsSat (P : Option LftVar → Prop) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => Values.LftsSat P τs
  | .mutBorrow α τ_p τ_c => P α ∧ τ_p.LftsSat P ∧ τ_c.LftsSat P
  | .shrBorrow α τ => P α ∧ τ.LftsSat P
  | .mutLoan α τ => P α ∧ τ.LftsSat P
  | .shrLoan α τ => P α ∧ τ.LftsSat P
  | .resBorrow α τ_p β τ_f => P α ∧ P β ∧ τ_p.LftsSat P ∧ τ_f.LftsSat P
  | .resLoan α τ_p τ_c β τ_f =>
      P α ∧ P β ∧ τ_p.LftsSat P ∧ τ_c.LftsSat P ∧ τ_f.LftsSat P
  | .box τ => τ.LftsSat P
  | .adt _ αs τs => (∀ α ∈ αs, P α) ∧ Values.LftsSat P τs
  | .cons _ _ _ υs => Values.LftsSat P υs
  | .bot _ => True
  | .fnPtr _ C τs τ =>
      (∀ a ∈ LftVarConstraint.lifetimes C, P (some (.free a))) ∧
        Values.LftsSat P τs ∧ τ.LftsSat P
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.LftsSat P ∧ τ₁.LftsSat P

/-- `Value.LftsSat` for every element of a list. Proof-only. -/
def Values.LftsSat (P : Option LftVar → Prop) : List Value → Prop
  | [] => True
  | τ :: τs => τ.LftsSat P ∧ Values.LftsSat P τs
end

theorem Values.lftsSat_iff {P : Option LftVar → Prop} {τs : List Value} :
    Values.LftsSat P τs ↔ ∀ τ ∈ τs, τ.LftsSat P := by
  induction τs with
  | nil => simp [Values.LftsSat]
  | cons τ τs ih => simp [Values.LftsSat, ih]

/-- Valid lifetimes are an instance of `Value.LftsSat`. -/
theorem Value.AllValidLifetimes.lftsSat {Γ : LftCtx} :
    ∀ {τ : Value} {A : List Nat}, τ.AllValidLifetimes Γ A →
      τ.LftsSat (fun α => ∃ A', LftValidOrBound Γ α A') := by
  intro τ
  induction τ using Value.induct with
  | lit | var | bot | symbolic => intro _ _; simp only [Value.LftsSat]
  | tuple τs ih =>
      intro _ h
      rw [Value.AllValidLifetimes, Values.allValid_iff] at h
      rw [Value.LftsSat, Values.lftsSat_iff]
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro _ h
      simp only [Value.AllValidLifetimes] at h
      exact ⟨⟨_, h.1⟩, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro _ h
      simp only [Value.AllValidLifetimes] at h
      exact ⟨⟨_, h.1⟩, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro _ h
      simp only [Value.AllValidLifetimes] at h
      exact ⟨⟨_, h.1⟩, ⟨_, h.2.1⟩, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro _ h
      simp only [Value.AllValidLifetimes] at h
      exact ⟨⟨_, h.1⟩, ⟨_, h.2.1⟩, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro _ h
      rw [Value.AllValidLifetimes] at h
      exact ih h
  | adt T αs τs ih =>
      intro _ h
      rw [Value.AllValidLifetimes, Values.allValid_iff] at h
      rw [Value.LftsSat, Values.lftsSat_iff]
      exact ⟨fun α hα => ⟨_, h.1 α hα⟩, fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      intro _ h
      rw [Value.AllValidLifetimes, Values.allValid_iff] at h
      rw [Value.LftsSat, Values.lftsSat_iff]
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro _ h
      rw [Value.AllValidLifetimes, Values.allValid_iff] at h
      rw [Value.LftsSat, Values.lftsSat_iff]
      exact ⟨fun a ha => ⟨[], h.1 a ha⟩, fun τ' hτ' => ihs τ' hτ' (h.2.2.1 τ' hτ'), ih h.2.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro _ h
      simp only [Value.AllValidLifetimes] at h
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- Live lifetimes are an instance of `Value.LftsSat`. -/
theorem Value.AllLiveLifetimes.lftsSat {Γ : LftCtx} :
    ∀ {τ : Value} {A : List Nat}, τ.AllLiveLifetimes Γ A →
      τ.LftsSat (fun α => ∃ A', LftLiveOrBound Γ α A') := by
  intro τ
  induction τ using Value.induct with
  | lit | var | bot | symbolic => intro _ _; simp only [Value.LftsSat]
  | tuple τs ih =>
      intro _ h
      rw [Value.AllLiveLifetimes, Values.allLive_iff] at h
      rw [Value.LftsSat, Values.lftsSat_iff]
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro _ h
      simp only [Value.AllLiveLifetimes] at h
      exact ⟨⟨_, h.1⟩, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro _ h
      simp only [Value.AllLiveLifetimes] at h
      exact ⟨⟨_, h.1⟩, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro _ h
      simp only [Value.AllLiveLifetimes] at h
      exact ⟨⟨_, h.1⟩, ⟨_, h.2.1⟩, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro _ h
      simp only [Value.AllLiveLifetimes] at h
      exact ⟨⟨_, h.1⟩, ⟨_, h.2.1⟩, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro _ h
      rw [Value.AllLiveLifetimes] at h
      exact ih h
  | adt T αs τs ih =>
      intro _ h
      rw [Value.AllLiveLifetimes, Values.allLive_iff] at h
      rw [Value.LftsSat, Values.lftsSat_iff]
      exact ⟨fun α hα => ⟨_, h.1 α hα⟩, fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      intro _ h
      rw [Value.AllLiveLifetimes, Values.allLive_iff] at h
      rw [Value.LftsSat, Values.lftsSat_iff]
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro _ h
      rw [Value.AllLiveLifetimes, Values.allLive_iff] at h
      rw [Value.LftsSat, Values.lftsSat_iff]
      exact ⟨fun a ha => ⟨[], h.1 a ha⟩, fun τ' hτ' => ihs τ' hτ' (h.2.2.1 τ' hτ'), ih h.2.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro _ h
      simp only [Value.AllLiveLifetimes] at h
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- The identity map on free lifetimes changes nothing. -/
@[simp] theorem LftVar.mapFree_id (α : Option LftVar) : LftVar.mapFree (fun a => a) α = α := by
  rcases α with _ | (a | b)
  · rfl
  · rfl
  · rfl

/-- The identity map on free lifetimes, as a function. -/
theorem LftVar.mapFree_id_fun : LftVar.mapFree (fun a => a) = id :=
  funext LftVar.mapFree_id

/-- The identity map on free lifetimes does not change constraints. -/
@[simp] theorem LftVarConstraint.mapFree_id (C : List LftVarConstraint) :
    LftVarConstraint.mapFree (fun a => a) C = C := by
  simp only [LftVarConstraint.mapFree, LftVar.mapFree_id]
  exact List.map_id' C

/-- Maps on the free lifetimes of constraints compose. -/
theorem LftVarConstraint.mapFree_comp (g₁ g₂ : Option Lifetime → Option Lifetime)
    (C : List LftVarConstraint) :
    LftVarConstraint.mapFree g₂ (LftVarConstraint.mapFree g₁ C) =
      LftVarConstraint.mapFree (fun α => g₂ (g₁ α)) C := by
  simp only [LftVarConstraint.mapFree, List.map_map, Function.comp_def, LftVar.mapFree_mapFree]

/-- The identity lifetime map changes nothing. -/
theorem Value.mapOptLifetimes_id : ∀ τ : Value, τ.mapOptLifetimes (fun α => α) = τ := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.mapOptLifetimes]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes]
      rw [List.map_congr_left ih, List.map_id']
  | mutBorrow α τ_p τ_c ihp ihc => simp only [Value.mapOptLifetimes, LftVar.mapFree_id, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Value.mapOptLifetimes, LftVar.mapFree_id, ih]
  | box τ ih | bot τ ih => simp only [Value.mapOptLifetimes, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, LftVar.mapFree_id, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Value.mapOptLifetimes, LftVar.mapFree_id, ihp, ihf]
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, LftVar.mapFree_id_fun, List.map_id]
      rw [List.map_congr_left ih, List.map_id']
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.mapOptLifetimes]
      rw [List.map_congr_left ihτ, List.map_congr_left ihυ, List.map_id', List.map_id']
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, LftVarConstraint.mapFree_id, ih]
      rw [List.map_congr_left ihs, List.map_id']
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.mapOptLifetimes, ih₀, ih₁]

/-- The identity lifetime map changes nothing outside the layout annotations. -/
theorem Value.mapOptLifetimesNoLayout_id :
    ∀ τ : Value, τ.mapOptLifetimesNoLayout (fun α => α) = τ := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic | bot => simp only [Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      rw [List.map_congr_left ih, List.map_id']
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.mapOptLifetimesNoLayout, LftVar.mapFree_id, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Value.mapOptLifetimesNoLayout, LftVar.mapFree_id, ih]
  | box τ ih => simp only [Value.mapOptLifetimesNoLayout, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimesNoLayout, LftVar.mapFree_id, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimesNoLayout, LftVar.mapFree_id, ihp, ihf]
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimesNoLayout, LftVar.mapFree_id_fun, List.map_id]
      rw [List.map_congr_left ih, List.map_id']
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimesNoLayout]
      rw [List.map_congr_left ihυ, List.map_id']
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimesNoLayout, LftVarConstraint.mapFree_id, ih]
      rw [List.map_congr_left ihs, List.map_id']
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.mapOptLifetimesNoLayout, ih₀, ih₁]

/-- Lifetime maps compose. -/
theorem Value.mapOptLifetimes_comp (g₁ g₂ : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, (τ.mapOptLifetimes g₁).mapOptLifetimes g₂ =
      τ.mapOptLifetimes (fun α => g₂ (g₁ α)) := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.mapOptLifetimes]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc => simp only [Value.mapOptLifetimes, LftVar.mapFree_mapFree, Function.comp_def, ihp,
      ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Value.mapOptLifetimes, LftVar.mapFree_mapFree, Function.comp_def, ih]
  | box τ ih | bot τ ih => simp only [Value.mapOptLifetimes, ih]
  | resLoan α p c β f ihp ihc ihf => simp only [Value.mapOptLifetimes, LftVar.mapFree_mapFree, Function.comp_def, ihp,
      ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Value.mapOptLifetimes, LftVar.mapFree_mapFree, Function.comp_def, ihp, ihf]
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, List.map_map, Function.comp_def, LftVar.mapFree_mapFree]
      rw [List.map_congr_left ih]
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.mapOptLifetimes, List.map_map, Function.comp_def]
      rw [List.map_congr_left ihτ, List.map_congr_left ihυ]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, List.map_map, Function.comp_def, ih,
        LftVarConstraint.mapFree_comp]
      rw [List.map_congr_left ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.mapOptLifetimes, ih₀, ih₁]

/-- Lifetime maps do not change shapes. -/
theorem Value.shape_mapOptLifetimes (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, (τ.mapOptLifetimes g).shape = τ.shape := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.mapOptLifetimes, Value.shape]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes, Value.shape, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc => simp only [Value.mapOptLifetimes, Value.shape, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih | bot τ ih =>
      simp only [Value.mapOptLifetimes, Value.shape, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.shape, ihc]
  | resBorrow α p β f ihp ihf => simp only [Value.mapOptLifetimes, Value.shape, ihp, ihf]
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, Value.shape, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.mapOptLifetimes, Value.shape, List.map_map]
      exact congrArg _ (List.map_congr_left ihτ)
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.shape, List.map_map, Function.comp_def, ih]
      rw [List.map_congr_left ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.mapOptLifetimes, Value.shape, ih₀]

private theorem killRels_map {Ξ : LftCtx} {F G : Value → Value} :
    ∀ {τs : List Value}, (∀ τ ∈ τs, KillRel Ξ (F τ) (G τ)) →
      KillRels Ξ (τs.map F) (τs.map G)
  | [], _ => trivial
  | τ :: τs, h => ⟨h τ (by simp), killRels_map (fun υ hυ => h υ (by simp [hυ]))⟩

/-- A lifetime whose free part is live is not changed by `killOpt`. -/
private theorem killOpt_eq_self_of {Ξ : LftCtx} {x : Option LftVar}
    (h : ∀ a, x = some (.free a) → LftLive Ξ a) : Ξ.killOpt x = x := by
  rcases x with _ | (a | b)
  · exact LftCtx.killOpt_none Ξ
  · exact endLifetime_eq_self (h a rfl)
  · exact LftCtx.killOpt_bound Ξ b

/-- Two lifetime images of `τ` are related by `KillRel Ξ` when, on the lifetimes
    of `τ` outside its layout annotations, the second map is the first one
    followed by `Ξ.killOpt`. The layout annotations only need equal shapes,
    which lifetime maps preserve. The constraints of a function pointer are
    compared with `end_Ξ` exactly. The first map must send the lifetimes
    satisfying `P` (`∅` included) to `∅` or to lifetimes live in `Ξ`. -/
theorem killRel_mapOpt {Ξ : LftCtx} {P : Option LftVar → Prop}
    {f g h : Option Lifetime → Option Lifetime}
    (hfgh : ∀ α, P α →
      Ξ.killOpt (LftVar.mapFree f α) = LftVar.mapFree h (LftVar.mapFree g α))
    (hP0 : P none)
    (hkeep : ∀ α, P α → ∀ a, LftVar.mapFree f α = some (.free a) → LftLive Ξ a) :
    ∀ τ : Value, τ.LftsSat P →
      KillRel Ξ (τ.mapOptLifetimes f) ((τ.mapOptLifetimesNoLayout g).mapOptLifetimes h) := by
  intro τ
  induction τ using Value.induct with
  | lit l => intro _; simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel]
  | var a => intro _; simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel]
  | symbolic s l =>
      intro _
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel, and_self]
  | tuple τs ih =>
      intro hP
      rw [Value.LftsSat, Values.lftsSat_iff] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel, List.map_map]
      exact killRels_map (fun τ hτ => ih τ hτ (hP τ hτ))
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hP
      simp only [Value.LftsSat] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel]
      exact ⟨(hfgh α hP.1).symm, ihp hP.2.1, ihc hP.2.2⟩
  | shrBorrow α τ ih =>
      intro hP
      simp only [Value.LftsSat] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel]
      exact ⟨(hfgh α hP.1).symm, ih hP.2⟩
  | mutLoan α τ ih =>
      intro hP
      simp only [Value.LftsSat] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel]
      exact ⟨(hfgh α hP.1).symm, ih hP.2⟩
  | shrLoan α τ ih =>
      intro hP
      simp only [Value.LftsSat] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel]
      exact ⟨(hfgh α hP.1).symm, ih hP.2⟩
  | resLoan α p c β f' ihp ihc ihf =>
      intro hP
      simp only [Value.LftsSat] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel]
      exact ⟨(hfgh α hP.1).symm, (hfgh β hP.2.1).symm, ihp hP.2.2.1, ihc hP.2.2.2.1,
        ihf hP.2.2.2.2⟩
  | resBorrow α p β f' ihp ihf =>
      intro hP
      simp only [Value.LftsSat] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel]
      exact ⟨(hfgh α hP.1).symm, (hfgh β hP.2.1).symm, ihp hP.2.2.1, ihf hP.2.2.2⟩
  | box τ ih =>
      intro hP
      simp only [Value.LftsSat] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel]
      exact ih hP
  | adt T αs τs ih =>
      intro hP
      rw [Value.LftsSat, Values.lftsSat_iff] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel, List.map_map,
        true_and]
      refine ⟨?_, killRels_map (fun τ hτ => ih τ hτ (hP.2 τ hτ))⟩
      exact List.map_congr_left (fun α hα => (hfgh α (hP.1 α hα)).symm)
  | cons T n τs υs _ ihυ =>
      intro hP
      rw [Value.LftsSat, Values.lftsSat_iff] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel, List.map_map,
        true_and]
      refine ⟨List.map_congr_left (fun τ _ => ?_),
        killRels_map (fun υ hυ => ihυ υ hυ (hP υ hυ))⟩
      simp only [Function.comp_apply, Value.shape_mapOptLifetimes]
  | bot τ _ =>
      intro _
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel,
        Value.shape_mapOptLifetimes]
  | fnPtr n C τs τ ihs ih =>
      intro hP
      rw [Value.LftsSat, Values.lftsSat_iff] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel, List.map_map,
        true_and]
      refine ⟨?_, killRels_map (fun τ' hτ' => ihs τ' hτ' (hP.2.1 τ' hτ')), ih hP.2.2⟩
      have hgood : ∀ c ∈ C, ∀ e, (e = c.shorter ∨ e = c.longer) →
          (∀ a, LftVar.mapFree f e = some (.free a) → LftLive Ξ a) ∧
            LftVar.mapFree h (LftVar.mapFree g e) = LftVar.mapFree f e := by
        intro c hc e he
        have key : P e → (∀ a, LftVar.mapFree f e = some (.free a) → LftLive Ξ a) ∧
            LftVar.mapFree h (LftVar.mapFree g e) = LftVar.mapFree f e := fun hPe =>
          ⟨hkeep e hPe, by rw [← hfgh e hPe, killOpt_eq_self_of (hkeep e hPe)]⟩
        rcases e with _ | (a | b)
        · exact key hP0
        · refine key (hP.1 a (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, ?_⟩))
          rcases he with he | he
          · exact Or.inl (LftVar.mem_freeLifetimes.mpr he.symm)
          · exact Or.inr (LftVar.mem_freeLifetimes.mpr he.symm)
        · exact ⟨by simp [LftVar.mapFree], rfl⟩
      have hlive : ∀ a ∈ LftVarConstraint.lifetimes (LftVarConstraint.mapFree f C),
          LftLive Ξ a := by
        intro a ha
        obtain ⟨c', hc', hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp ha
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        rcases hm with hm | hm
        · exact (hgood c hc _ (Or.inl rfl)).1 a (LftVar.mem_freeLifetimes.mp hm)
        · exact (hgood c hc _ (Or.inr rfl)).1 a (LftVar.mem_freeLifetimes.mp hm)
      rw [endConstraints_eq_self hlive]
      simp only [LftVarConstraint.mapFree, List.map_map]
      refine List.map_congr_left (fun c hc => ?_)
      simp only [Function.comp_apply, (hgood c hc _ (Or.inl rfl)).2,
        (hgood c hc _ (Or.inr rfl)).2]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hP
      simp only [Value.LftsSat] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel, true_and]
      exact ⟨ih₀ hP.1, ih₁ hP.2⟩

/-- Lifetime maps keep a type locally closed: they leave bound lifetimes
    unchanged. -/
theorem Value.LC_mapOptLifetimes (g : Option Lifetime → Option Lifetime) :
    ∀ (τ : Value) {A : List Nat}, τ.LC A → (τ.mapOptLifetimes g).LC A := by
  intro τ
  induction τ using Value.induct with
  | lit _ => intro A h; simpa only [Value.mapOptLifetimes] using h
  | var _ => intro A h; simpa only [Value.mapOptLifetimes] using h
  | tuple τs ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes, Values.LC_iff, List.mem_map] at h ⊢
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (h τ hτ)
  | mutBorrow _ _ _ ihp ihc =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow _ _ ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ih h.2⟩
  | mutLoan _ _ ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ih h.2⟩
  | shrLoan _ _ ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ih h.2⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ihp h.2.1, ihc h.2.2.1, LftVar.LC_mapFree g h.2.2.2.1,
        ihf h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ihp h.2.1, LftVar.LC_mapFree g h.2.2.1, ihf h.2.2.2⟩
  | box _ ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ih h
  | adt _ αs τs ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes, Values.LC_iff, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨α, hα, rfl⟩
        exact LftVar.LC_mapFree g (h.1 α hα)
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ih τ hτ (h.2 τ hτ)
  | cons _ _ τs υs ihτ ihυ =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes, Values.LC_iff, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ihτ τ hτ (h.1 τ hτ)
      · rintro _ ⟨υ, hυ, rfl⟩
        exact ihυ υ hυ (h.2 υ hυ)
  | bot _ ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ih h
  | fnPtr _ C τs τ ihs ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes, LftVarConstraint.mapFree, Values.LC_iff,
        List.mem_map] at h ⊢
      refine ⟨?_, ?_, ih h.2.2⟩
      · rintro _ ⟨c, hc, rfl⟩
        exact ⟨LftVar.LC_mapFree g (h.1 c hc).1, LftVar.LC_mapFree g (h.1 c hc).2⟩
      · rintro _ ⟨τ', hτ', rfl⟩
        exact ihs τ' hτ' (h.2.1 τ' hτ')
  | symbolic _ _ => intro A h; simpa only [Value.mapOptLifetimes] using h
  | ifThenElse _ _ _ ih₀ ih₁ =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- Converse of `LftVar.LC_mapFree`: free and absent lifetimes are always
    locally closed, and bound ones are left unchanged by the map. -/
theorem LftVar.LC_of_mapFree (g : Option Lifetime → Option Lifetime) {A : List Nat}
    {α : Option LftVar} (h : LftVar.LC A (LftVar.mapFree g α)) : LftVar.LC A α := by
  rcases α with _ | (a | b)
  · trivial
  · trivial
  · exact h

/-- Converse of `Value.LC_mapOptLifetimes`. -/
theorem Value.LC_of_mapOptLifetimes (g : Option Lifetime → Option Lifetime) :
    ∀ (τ : Value) {A : List Nat}, (τ.mapOptLifetimes g).LC A → τ.LC A := by
  intro τ
  induction τ using Value.induct with
  | lit _ => intro A h; simpa only [Value.mapOptLifetimes] using h
  | var _ => intro A h; simpa only [Value.mapOptLifetimes] using h
  | tuple τs ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes, Values.LC_iff, List.mem_map] at h ⊢
      intro τ hτ
      exact ih τ hτ (h _ ⟨τ, hτ, rfl⟩)
  | mutBorrow _ _ _ ihp ihc =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_of_mapFree g h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow _ _ ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_of_mapFree g h.1, ih h.2⟩
  | mutLoan _ _ ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_of_mapFree g h.1, ih h.2⟩
  | shrLoan _ _ ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_of_mapFree g h.1, ih h.2⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_of_mapFree g h.1, ihp h.2.1, ihc h.2.2.1,
        LftVar.LC_of_mapFree g h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ⟨LftVar.LC_of_mapFree g h.1, ihp h.2.1, LftVar.LC_of_mapFree g h.2.2.1,
        ihf h.2.2.2⟩
  | box _ ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ih h
  | adt _ αs τs ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes, Values.LC_iff, List.mem_map] at h ⊢
      refine ⟨fun α hα => LftVar.LC_of_mapFree g (h.1 _ ⟨α, hα, rfl⟩), ?_⟩
      intro τ hτ
      exact ih τ hτ (h.2 _ ⟨τ, hτ, rfl⟩)
  | cons _ _ τs υs ihτ ihυ =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes, Values.LC_iff, List.mem_map] at h ⊢
      refine ⟨fun τ hτ => ihτ τ hτ (h.1 _ ⟨τ, hτ, rfl⟩), ?_⟩
      intro υ hυ
      exact ihυ υ hυ (h.2 _ ⟨υ, hυ, rfl⟩)
  | bot _ ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ih h
  | fnPtr _ C τs τ ihs ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes, LftVarConstraint.mapFree, Values.LC_iff,
        List.mem_map] at h ⊢
      refine ⟨?_, fun τ' hτ' => ihs τ' hτ' (h.2.1 _ ⟨τ', hτ', rfl⟩), ih h.2.2⟩
      intro c hc
      have hc' := h.1 _ ⟨c, hc, rfl⟩
      exact ⟨LftVar.LC_of_mapFree g hc'.1, LftVar.LC_of_mapFree g hc'.2⟩
  | symbolic _ _ => intro A h; simpa only [Value.mapOptLifetimes] using h
  | ifThenElse _ _ _ ih₀ ih₁ =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimes] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- `Value.LC_mapOptLifetimes` for maps outside the layout annotations. -/
theorem Value.LC_mapOptLifetimesNoLayout (g : Option Lifetime → Option Lifetime) :
    ∀ (τ : Value) {A : List Nat}, τ.LC A → (τ.mapOptLifetimesNoLayout g).LC A := by
  intro τ
  induction τ using Value.induct with
  | lit _ => intro A h; simpa only [Value.mapOptLifetimesNoLayout] using h
  | var _ => intro A h; simpa only [Value.mapOptLifetimesNoLayout] using h
  | tuple τs ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimesNoLayout, Values.LC_iff, List.mem_map] at h ⊢
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (h τ hτ)
  | mutBorrow _ _ _ ihp ihc =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimesNoLayout] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow _ _ ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimesNoLayout] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ih h.2⟩
  | mutLoan _ _ ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimesNoLayout] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ih h.2⟩
  | shrLoan _ _ ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimesNoLayout] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ih h.2⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimesNoLayout] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ihp h.2.1, ihc h.2.2.1, LftVar.LC_mapFree g h.2.2.2.1,
        ihf h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimesNoLayout] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ihp h.2.1, LftVar.LC_mapFree g h.2.2.1, ihf h.2.2.2⟩
  | box _ ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimesNoLayout] at h ⊢
      exact ih h
  | adt _ αs τs ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimesNoLayout, Values.LC_iff, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨α, hα, rfl⟩
        exact LftVar.LC_mapFree g (h.1 α hα)
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ih τ hτ (h.2 τ hτ)
  | cons _ _ τs υs _ ihυ =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimesNoLayout, Values.LC_iff, List.mem_map] at h ⊢
      refine ⟨h.1, ?_⟩
      rintro _ ⟨υ, hυ, rfl⟩
      exact ihυ υ hυ (h.2 υ hυ)
  | bot _ _ => intro A h; simpa only [Value.mapOptLifetimesNoLayout] using h
  | fnPtr _ C τs τ ihs ih =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimesNoLayout, LftVarConstraint.mapFree,
        Values.LC_iff, List.mem_map] at h ⊢
      refine ⟨?_, ?_, ih h.2.2⟩
      · rintro _ ⟨c, hc, rfl⟩
        exact ⟨LftVar.LC_mapFree g (h.1 c hc).1, LftVar.LC_mapFree g (h.1 c hc).2⟩
      · rintro _ ⟨τ', hτ', rfl⟩
        exact ihs τ' hτ' (h.2.1 τ' hτ')
  | symbolic _ _ => intro A h; simpa only [Value.mapOptLifetimesNoLayout] using h
  | ifThenElse _ _ _ ih₀ ih₁ =>
      intro A h
      simp only [Value.LC, Value.mapOptLifetimesNoLayout] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- Lifetime maps preserve well-formedness. -/
theorem Value.wellFormed_mapOptLifetimes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (g : Option Lifetime → Option Lifetime) {τ : Value} (hw : τ.WellFormed D Δ) :
    (τ.mapOptLifetimes g).WellFormed D Δ :=
  ⟨Value.LC_mapOptLifetimes g τ hw.1,
    ((Value.compat_mapOptLifetimes hD g hw).wellFormedRec_iff hD).mp hw.2⟩

/-- Lifetime maps outside the layout annotations preserve well-formedness. -/
theorem Value.wellFormed_mapOptLifetimesNoLayout {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} (g : Option Lifetime → Option Lifetime) {τ : Value}
    (hw : τ.WellFormed D Δ) : (τ.mapOptLifetimesNoLayout g).WellFormed D Δ :=
  ⟨Value.LC_mapOptLifetimesNoLayout g τ hw.1,
    ((Value.compat_mapOptLifetimesNoLayout hD g hw).wellFormedRec_iff hD).mp hw.2⟩

/-- Moveability only depends on which lifetimes outside the layout annotations
    are `∅`: two lifetime images of `τ` agreeing on that are equally
    moveable. -/
theorem Value.isMoveable_mapOpt_transport {D : DeclCtx} {Δ : TyVarCtx}
    {P : Option LftVar → Prop} {f g h : Option Lifetime → Option Lifetime}
    (hfgh : ∀ α, P α →
      (LftVar.mapFree f α = none ↔ LftVar.mapFree h (LftVar.mapFree g α) = none)) :
    ∀ τ : Value, τ.LftsSat P → (τ.mapOptLifetimes f).isMoveable D Δ →
      ((τ.mapOptLifetimesNoLayout g).mapOptLifetimes h).isMoveable D Δ := by
  let F : Value → Value := fun τ => τ.mapOptLifetimes f
  let G : Value → Value := fun τ => (τ.mapOptLifetimesNoLayout g).mapOptLifetimes h
  have hall : ∀ τs : List Value, (∀ τ ∈ τs, (F τ).isMoveable D Δ → (G τ).isMoveable D Δ) →
      Values.isMoveable D Δ (τs.map F) → Values.isMoveable D Δ (τs.map G) := by
    intro τs ih hm
    induction τs with
    | nil => trivial
    | cons τ τs ihτs =>
        exact ⟨ih τ (by simp) hm.1, ihτs (fun σ hσ => ih σ (by simp [hσ])) hm.2⟩
  have hsel : ∀ (τs : List Value) (bs : List Bool),
      (∀ τ ∈ τs, (F τ).isMoveable D Δ → (G τ).isMoveable D Δ) →
      Values.isMoveableSel D Δ (τs.map F) bs → Values.isMoveableSel D Δ (τs.map G) bs := by
    intro τs
    induction τs with
    | nil => intro _ _ _; trivial
    | cons τ τs ihτs =>
        intro bs ih hm
        cases bs with
        | nil => trivial
        | cons b bs =>
            exact ⟨fun hb => ih τ (by simp) (hm.1 hb),
              ihτs bs (fun σ hσ => ih σ (by simp [hσ])) hm.2⟩
  intro τ
  induction τ using Value.induct with
  | lit | mutBorrow | shrBorrow | resBorrow | box | bot | fnPtr | symbolic =>
      intro _ _
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | var a =>
      intro _ hm
      simpa only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout,
        Value.isMoveable] using hm
  | tuple τs ih =>
      intro hP hm
      rw [Value.LftsSat, Values.lftsSat_iff] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, Value.isMoveable,
        List.map_map] at hm ⊢
      exact hall τs (fun τ hτ => ih τ hτ (hP τ hτ)) hm
  | mutLoan α τ ih =>
      intro hP hm
      simp only [Value.LftsSat] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout,
        Value.isMoveable] at hm ⊢
      exact ⟨(hfgh α hP.1).mp hm.1, ih hP.2 hm.2⟩
  | shrLoan α τ ih =>
      intro hP hm
      simp only [Value.LftsSat] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout,
        Value.isMoveable] at hm ⊢
      exact ⟨(hfgh α hP.1).mp hm.1, ih hP.2 hm.2⟩
  | resLoan α p c β f' _ _ ihf =>
      intro hP hm
      simp only [Value.LftsSat] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout,
        Value.isMoveable] at hm ⊢
      exact ⟨(hfgh α hP.1).mp hm.1, (hfgh β hP.2.1).mp hm.2.1, ihf hP.2.2.2.2 hm.2.2⟩
  | adt T αs τs ih =>
      intro hP hm
      rw [Value.LftsSat, Values.lftsSat_iff] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, Value.isMoveable,
        List.map_map] at hm ⊢
      obtain ⟨T_d, C, hd, hC, hs⟩ := hm
      exact ⟨T_d, C, hd, hC, hsel τs C (fun τ hτ => ih τ hτ (hP.2 τ hτ)) hs⟩
  | cons T n τs υs _ ihυ =>
      intro hP hm
      rw [Value.LftsSat, Values.lftsSat_iff] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, Value.isMoveable,
        List.map_map] at hm ⊢
      exact hall υs (fun υ hυ => ihυ υ hυ (hP υ hυ)) hm
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hP hm
      simp only [Value.LftsSat] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout,
        Value.isMoveable] at hm ⊢
      exact ⟨ih₀ hP.1 hm.1, ih₁ hP.2 hm.2⟩

/-! ### Forgettability along a lifetime map -/

/-- Instantiating a declaration without type variables, with lifetime
    arguments that are not bound (so not shifted under binders), only maps
    lifetimes. -/
theorem mapOptLifetimes_substDecl {F : Finset Lifetime}
    {αs : List (Option LftVar)} (hαs : αs.map (·.map (LftVar.shift 0)) = αs)
    {g k : Option Lifetime → Option Lifetime}
    (hk : ∀ x, (lftDecl F).substLftVar αs (LftVar.mapFree g x) = LftVar.mapFree k x) :
    ∀ τ : Value, (τ.mapOptLifetimes g).substDecl (lftDecl F) αs [] = τ.mapOptLifetimes k := by
  intro τ
  induction τ using Value.induct with
  | lit | symbolic => simp only [Value.mapOptLifetimes, Value.substDecl]
  | var a => simp [Value.mapOptLifetimes, Value.substDecl, lftDecl_tyArg]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes, Value.substDecl, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.mapOptLifetimes, Value.substDecl, ihp, ihc, hk]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Value.mapOptLifetimes, Value.substDecl, ih, hk]
  | box τ ih | bot τ ih => simp only [Value.mapOptLifetimes, Value.substDecl, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.substDecl, ihp, ihc, ihf, hk]
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimes, Value.substDecl, ihp, ihf, hk]
  | adt T βs τs ih =>
      simp only [Value.mapOptLifetimes, Value.substDecl, List.map_map, Function.comp_def, hk]
      rw [List.map_congr_left ih]
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.mapOptLifetimes, Value.substDecl, List.map_map, Function.comp_def]
      rw [List.map_congr_left ihτ, List.map_congr_left ihυ]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.substDecl, hαs, List.map_nil, List.map_map,
        Function.comp_def, ih, TypeDecl.substConstraints, LftVarConstraint.mapFree, hk]
      rw [List.map_congr_left ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.mapOptLifetimes, Value.substDecl, ih₀, ih₁]

/-- **Forgettability along a lifetime map.** If the lifetimes of a type are all
    live in `Ξ` (or `∅`), its forgettability in `Ξ` is transported to `Γ` by
    any lifetime map `σ` sending the constraints of `Ξ` to valid orderings of
    `Γ`. No condition is needed on the dead lifetimes of `Ξ`: the derivation is
    instantiated through a declaration binding only the live lifetimes of `Ξ`,
    which sends every other lifetime to `∅`. -/
theorem Forgettable.mapLive {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ Γ : LftCtx} {inside : Bool} {τ : Value}
    (g : Option Lifetime → Option Lifetime) (σ : Lifetime → Lifetime)
    (hg : ∀ α a, g α = some a → LftLive Ξ a)
    (hc : ∀ c ∈ Ξ.constraints,
      LftLe Γ (some (.free (σ c.shorter))) (some (.free (σ c.longer))))
    (ha : (τ.mapOptLifetimes g).ArityOk D)
    (h : Forgettable D Δ Ξ ∅ inside (τ.mapOptLifetimes g)) :
    Forgettable D Δ Γ ∅ inside (τ.mapOptLifetimes (fun α => (g α).map σ)) := by
  let F := Ξ.live
  let αs : List (Option LftVar) := F.toList.map (fun β => some (LftVar.free (σ β)))
  have hdead : ∀ {α}, LftDead Ξ α → LftDead Γ ((lftDecl F).substLftVar αs α) := by
    intro α hα
    cases hα with
    | empty => exact .empty
    | @mem a hn =>
        simp only [TypeDecl.substLftVar]
        rw [lftDecl_lftArg_none hn]
        exact .empty
  have hlft : LftSubstOk (lftDecl F) αs Ξ Γ := by
    refine ⟨?_, hdead, fun γ b he => ?_⟩
    · intro α β hl
      induction hl with
      | refl he => exact .refl (congrArg ((lftDecl F).substLftVar αs) he)
      | @assum a b hcon =>
          simp only [TypeDecl.substLftVar]
          rw [lftDecl_lftArg (σ := σ) (Ξ.liveValid ⟨a, b⟩ hcon).1,
            lftDecl_lftArg (σ := σ) (Ξ.liveValid ⟨a, b⟩ hcon).2]
          exact hc _ hcon
      | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
      | deadLe hd => exact .deadLe (hdead hd)
    · by_cases hγ : γ ∈ F
      · rw [lftDecl_lftArg hγ] at he
        cases he
      · rw [lftDecl_lftArg_none hγ] at he
        cases he
  have hok : SubstOk D Δ Δ (lftDecl F) αs [] Ξ Γ :=
    ⟨hlft, fun a hfa => by rw [lftDecl_tyArg]; exact .var rfl hfa,
      fun a _ => by rw [lftDecl_tyArg]; trivial,
      fun a hfa => by rw [lftDecl_tyArg]; exact fun _ _ _ _ _ => .var rfl hfa⟩
  have hs := Forgettable.substDecl (T_d := lftDecl F) (αs := αs) (ρs := []) hD h Γ hok ha
  have hαs : αs.map (·.map (LftVar.shift 0)) = αs := by
    simp only [αs, List.map_map, Function.comp_def, Option.map_some, LftVar.shift]
  have hk : ∀ x, (lftDecl F).substLftVar αs (LftVar.mapFree g x) =
      LftVar.mapFree (fun α => (g α).map σ) x := by
    have hval : ∀ o : Option Lifetime, (∀ a, o = some a → LftLive Ξ a) →
        (lftDecl F).substLftVar αs (LftVar.ofOpt o) = LftVar.ofOpt (o.map σ) := by
      intro o ho
      cases o with
      | none => rfl
      | some a =>
          simp only [LftVar.ofOpt, TypeDecl.substLftVar, Option.map_some]
          exact lftDecl_lftArg (ho a rfl)
    intro x
    rcases x with _ | (a | b)
    · exact hval (g none) (hg none)
    · exact hval (g (some a)) (hg (some a))
    · rfl
  rwa [Finset.image_empty, mapOptLifetimes_substDecl hαs hk] at hs

end BorrowCheck.BC

end
