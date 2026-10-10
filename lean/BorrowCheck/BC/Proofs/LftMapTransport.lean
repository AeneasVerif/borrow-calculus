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
def Value.LftsSat (P : Option Lifetime → Prop) : Value → Prop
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
  | .fnPtr τs τ => Values.LftsSat P τs ∧ τ.LftsSat P
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.LftsSat P ∧ τ₁.LftsSat P

/-- `Value.LftsSat` for every element of a list. Proof-only. -/
def Values.LftsSat (P : Option Lifetime → Prop) : List Value → Prop
  | [] => True
  | τ :: τs => τ.LftsSat P ∧ Values.LftsSat P τs
end

theorem Values.lftsSat_iff {P : Option Lifetime → Prop} {τs : List Value} :
    Values.LftsSat P τs ↔ ∀ τ ∈ τs, τ.LftsSat P := by
  induction τs with
  | nil => simp [Values.LftsSat]
  | cons τ τs ih => simp [Values.LftsSat, ih]

/-- Valid lifetimes are an instance of `Value.LftsSat`. -/
theorem Value.AllValidLifetimes.lftsSat {Γ : LftCtx} :
    ∀ {τ : Value}, τ.AllValidLifetimes Γ → τ.LftsSat (LftLiveOpt Γ) := by
  intro τ
  induction τ using Value.induct with
  | lit | var | bot | symbolic => intro _; simp only [Value.LftsSat]
  | tuple τs ih =>
      intro h
      rw [Value.AllValidLifetimes, Values.allValid_iff] at h
      rw [Value.LftsSat, Values.lftsSat_iff]
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [Value.AllValidLifetimes] at h
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro h
      simp only [Value.AllValidLifetimes] at h
      exact ⟨h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Value.AllValidLifetimes] at h
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [Value.AllValidLifetimes] at h
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro h
      rw [Value.AllValidLifetimes] at h
      exact ih h
  | adt T αs τs ih =>
      intro h
      rw [Value.AllValidLifetimes, Values.allValid_iff] at h
      rw [Value.LftsSat, Values.lftsSat_iff]
      exact ⟨h.1, fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      intro h
      rw [Value.AllValidLifetimes, Values.allValid_iff] at h
      rw [Value.LftsSat, Values.lftsSat_iff]
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | fnPtr τs τ ihs ih =>
      intro h
      rw [Value.AllValidLifetimes, Values.allValid_iff] at h
      rw [Value.LftsSat, Values.lftsSat_iff]
      exact ⟨fun τ' hτ' => ihs τ' hτ' (h.1 τ' hτ'), ih h.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.AllValidLifetimes] at h
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- Live lifetimes are an instance of `Value.LftsSat`. -/
theorem Value.AllLiveLifetimes.lftsSat {Γ : LftCtx} :
    ∀ {τ : Value}, τ.AllLiveLifetimes Γ → τ.LftsSat (LftLiveNonempty Γ) := by
  intro τ
  induction τ using Value.induct with
  | lit | var | bot | symbolic => intro _; simp only [Value.LftsSat]
  | tuple τs ih =>
      intro h
      rw [Value.AllLiveLifetimes, Values.allLive_iff] at h
      rw [Value.LftsSat, Values.lftsSat_iff]
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [Value.AllLiveLifetimes] at h
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro h
      simp only [Value.AllLiveLifetimes] at h
      exact ⟨h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Value.AllLiveLifetimes] at h
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [Value.AllLiveLifetimes] at h
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro h
      rw [Value.AllLiveLifetimes] at h
      exact ih h
  | adt T αs τs ih =>
      intro h
      rw [Value.AllLiveLifetimes, Values.allLive_iff] at h
      rw [Value.LftsSat, Values.lftsSat_iff]
      exact ⟨h.1, fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      intro h
      rw [Value.AllLiveLifetimes, Values.allLive_iff] at h
      rw [Value.LftsSat, Values.lftsSat_iff]
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | fnPtr τs τ ihs ih =>
      intro h
      rw [Value.AllLiveLifetimes, Values.allLive_iff] at h
      rw [Value.LftsSat, Values.lftsSat_iff]
      exact ⟨fun τ' hτ' => ihs τ' hτ' (h.1 τ' hτ'), ih h.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.AllLiveLifetimes] at h
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- The identity lifetime map changes nothing. -/
theorem Value.mapOptLifetimes_id : ∀ τ : Value, τ.mapOptLifetimes (fun α => α) = τ := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.mapOptLifetimes]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes]
      rw [List.map_congr_left ih, List.map_id']
  | mutBorrow α τ_p τ_c ihp ihc => simp only [Value.mapOptLifetimes, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih | bot τ ih =>
      simp only [Value.mapOptLifetimes, ih]
  | resLoan α p c β f ihp ihc ihf => simp only [Value.mapOptLifetimes, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Value.mapOptLifetimes, ihp, ihf]
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, List.map_id']
      rw [List.map_congr_left ih, List.map_id']
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.mapOptLifetimes]
      rw [List.map_congr_left ihτ, List.map_congr_left ihυ, List.map_id', List.map_id']
  | fnPtr τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, ih]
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
  | mutBorrow α τ_p τ_c ihp ihc => simp only [Value.mapOptLifetimesNoLayout, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      simp only [Value.mapOptLifetimesNoLayout, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimesNoLayout, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Value.mapOptLifetimesNoLayout, ihp, ihf]
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimesNoLayout, List.map_id']
      rw [List.map_congr_left ih, List.map_id']
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimesNoLayout]
      rw [List.map_congr_left ihυ, List.map_id']
  | fnPtr τs τ ihs ih =>
      simp only [Value.mapOptLifetimesNoLayout, ih]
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
  | mutBorrow α τ_p τ_c ihp ihc => simp only [Value.mapOptLifetimes, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih | bot τ ih =>
      simp only [Value.mapOptLifetimes, ih]
  | resLoan α p c β f ihp ihc ihf => simp only [Value.mapOptLifetimes, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Value.mapOptLifetimes, ihp, ihf]
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, List.map_map, Function.comp_def]
      rw [List.map_congr_left ih]
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.mapOptLifetimes, List.map_map, Function.comp_def]
      rw [List.map_congr_left ihτ, List.map_congr_left ihυ]
  | fnPtr τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, List.map_map, Function.comp_def, ih]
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
  | fnPtr τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.shape, List.map_map, Function.comp_def, ih]
      rw [List.map_congr_left ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.mapOptLifetimes, Value.shape, ih₀]

private theorem killRels_map {Ξ : LftCtx} {F G : Value → Value} :
    ∀ {τs : List Value}, (∀ τ ∈ τs, KillRel Ξ (F τ) (G τ)) →
      KillRels Ξ (τs.map F) (τs.map G)
  | [], _ => trivial
  | τ :: τs, h => ⟨h τ (by simp), killRels_map (fun υ hυ => h υ (by simp [hυ]))⟩

/-- Two lifetime images of `τ` are related by `KillRel Ξ` when, on the lifetimes
    of `τ` outside its layout annotations, the second map is the first one
    followed by `Ξ.killOpt`. The layout annotations only need equal shapes,
    which lifetime maps preserve. -/
theorem killRel_mapOpt {Ξ : LftCtx} {P : Option Lifetime → Prop}
    {f g h : Option Lifetime → Option Lifetime}
    (hfgh : ∀ α, P α → Ξ.killOpt (f α) = h (g α)) :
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
  | fnPtr τs τ ihs ih =>
      intro hP
      rw [Value.LftsSat, Values.lftsSat_iff] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel, List.map_map]
      exact ⟨killRels_map (fun τ' hτ' => ihs τ' hτ' (hP.1 τ' hτ')), ih hP.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hP
      simp only [Value.LftsSat] at hP
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, KillRel, true_and]
      exact ⟨ih₀ hP.1, ih₁ hP.2⟩

/-- Moveability only depends on which lifetimes outside the layout annotations
    are `∅`: two lifetime images of `τ` agreeing on that are equally
    moveable. -/
theorem Value.isMoveable_mapOpt_transport {D : DeclCtx} {Δ : TyVarCtx}
    {P : Option Lifetime → Prop} {f g h : Option Lifetime → Option Lifetime}
    (hfgh : ∀ α, P α → (f α = none ↔ h (g α) = none)) :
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

/-- A type declaration binding exactly the lifetimes of `F` (and no type
    variable), used to express a lifetime map as a declaration
    instantiation. -/
private noncomputable def lftDecl (F : Finset Lifetime) : TypeDecl :=
  { lifetimes := F.toList.map (fun α => ⟨α, .invariant⟩)
    typeVars := []
    constructors := []
    move := none
    callable := []
    hasCallable := false
    forget := []
    lifetimeConstraints := ∅ }

private theorem lftDecl_lftArg {F : Finset Lifetime} {σ : Lifetime → Lifetime}
    {α : Lifetime} (ha : α ∈ F) :
    (lftDecl F).lftArg (F.toList.map (fun β => some (σ β))) α = some (σ α) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
  have hn : ((lftDecl F).lifetimes.map LftBinder.name).Nodup := by
    simpa [lftDecl, Function.comp_def] using Finset.nodup_toList F
  have hi' : i < (lftDecl F).lifetimes.length := by simpa [lftDecl] using hi
  have hl := TypeDecl.lftArg_getElem (αs := F.toList.map (fun β => some (σ β))) hn hi'
  simpa [lftDecl, List.getElem?_eq_getElem hi] using hl

private theorem lftDecl_lftArg_none {F : Finset Lifetime}
    {αs : List (Option Lifetime)} {α : Lifetime} (ha : α ∉ F) :
    (lftDecl F).lftArg αs α = none := by
  cases hfind : (lftDecl F).lifetimes.findIdx? (fun b => b.name = α) with
  | none => simp [TypeDecl.lftArg, hfind]
  | some i =>
      obtain ⟨hi, hn, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
      have he : ((lftDecl F).lifetimes[i]).name = α := by simpa using hn
      obtain ⟨β, hb, hβ⟩ := List.mem_map.mp
        (show (lftDecl F).lifetimes[i] ∈
          F.toList.map (fun β => (⟨β, .invariant⟩ : LftBinder)) from List.getElem_mem hi)
      have hβα : β = α := (congrArg LftBinder.name hβ).trans he
      exact (ha (hβα ▸ Finset.mem_toList.mp hb)).elim

private theorem lftDecl_tyArg {F : Finset Lifetime} {τs : List Value} {a : String} :
    (lftDecl F).tyArg τs a = none := by
  simp [TypeDecl.tyArg, lftDecl]

/-- Instantiating a declaration without type variables only maps lifetimes. -/
private theorem mapOptLifetimes_substDecl {F : Finset Lifetime}
    {αs : List (Option Lifetime)} (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, (τ.mapOptLifetimes g).substDecl (lftDecl F) αs [] =
      τ.mapOptLifetimes (fun α => (g α).bind ((lftDecl F).lftArg αs)) := by
  intro τ
  induction τ using Value.induct with
  | lit | symbolic => simp only [Value.mapOptLifetimes, Value.substDecl]
  | var a => simp [Value.mapOptLifetimes, Value.substDecl, lftDecl_tyArg]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes, Value.substDecl, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc => simp only [Value.mapOptLifetimes, Value.substDecl, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Value.mapOptLifetimes, Value.substDecl, ih]
  | box τ ih | bot τ ih => simp only [Value.mapOptLifetimes, Value.substDecl, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.substDecl, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Value.mapOptLifetimes, Value.substDecl, ihp, ihf]
  | adt T βs τs ih =>
      simp only [Value.mapOptLifetimes, Value.substDecl, List.map_map, Function.comp_def]
      rw [List.map_congr_left ih]
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.mapOptLifetimes, Value.substDecl, List.map_map, Function.comp_def]
      rw [List.map_congr_left ihτ, List.map_congr_left ihυ]
  | fnPtr τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.substDecl, List.map_map, Function.comp_def, ih]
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
    (hc : ∀ c ∈ Ξ.constraints, LftLe Γ (some (σ c.shorter)) (some (σ c.longer)))
    (ha : (τ.mapOptLifetimes g).ArityOk D)
    (h : Forgettable D Δ Ξ ∅ inside (τ.mapOptLifetimes g)) :
    Forgettable D Δ Γ ∅ inside (τ.mapOptLifetimes (fun α => (g α).map σ)) := by
  let F := Ξ.live
  let αs := F.toList.map (fun β => some (σ β))
  have hdead : ∀ {α}, LftDead Ξ α → LftDead Γ (α.bind ((lftDecl F).lftArg αs)) := by
    intro α hα
    cases hα with
    | empty => exact .empty
    | @mem a hn =>
        simp only [Option.bind_some]
        rw [lftDecl_lftArg_none hn]
        exact .empty
  have hlft : LftSubstOk (lftDecl F) αs Ξ Γ := by
    refine ⟨?_, hdead⟩
    intro α β hl
    induction hl with
    | refl he => exact .refl (congrArg (fun α => α.bind ((lftDecl F).lftArg αs)) he)
    | @assum a b hcon =>
        simp only [Option.bind_some]
        rw [lftDecl_lftArg (σ := σ) (Ξ.liveValid ⟨a, b⟩ hcon).1,
          lftDecl_lftArg (σ := σ) (Ξ.liveValid ⟨a, b⟩ hcon).2]
        exact hc _ hcon
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd => exact .deadLe (hdead hd)
  have hok : SubstOk D Δ Δ (lftDecl F) αs [] Ξ Γ :=
    ⟨hlft, fun a hfa => by rw [lftDecl_tyArg]; exact .var rfl hfa⟩
  have hs := Forgettable.substDecl (T_d := lftDecl F) (αs := αs) (ρs := []) hD h Γ hok ha
  rw [Finset.image_empty, mapOptLifetimes_substDecl] at hs
  have he : (fun α => (g α).bind ((lftDecl F).lftArg αs)) = (fun α => (g α).map σ) := by
    funext α
    cases hga : g α with
    | none => rfl
    | some a =>
        simp only [Option.bind_some, Option.map_some]
        exact lftDecl_lftArg (hg α a hga)
  rwa [he] at hs

end BorrowCheck.BC

end
