/-
  BorrowCheck.BC.Proofs.LftMapTransport — transporting forgettability and
  moveability along arbitrary lifetime maps.

  The LLBCα function-pointer well-formedness requires the move and forget
  clauses of the callee for the type arguments in which `∅` is replaced with a
  fresh lifetime (`doc/Proofs/llbca.typ`, § Function pointers). Preserving that
  condition renames lifetimes outside the layout annotations of a type, while
  the layout annotations follow a different map. This file provides the
  BC-level ingredients:

  * `Ty.LftsSat P τ`: every lifetime of `τ` outside its layout annotations
    satisfies `P`;
  * `killRel_mapOpt`: two lifetime images of `τ` which agree (up to `killOpt`)
    outside the layout annotations are related by `KillRel`;
  * `Ty.isMoveable_mapOpt_transport`: moveability only depends on which
    lifetimes outside the layout annotations are `∅`;
  * `Forgettable.mapLive`: forgettability of a type whose lifetimes are all
    live is transported by any lifetime map preserving the constraints.
-/
module

public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.BC.Proofs.LifetimeMaps

@[expose] public section

namespace BorrowCheck.BC

mutual
/-- Every lifetime occurring in `τ` outside its layout annotations (the type
    carried by a bottom, the type arguments of a constructor application)
    satisfies `P`. The positions are those of `Ty.ValidLifetimes`.
    Proof-only. -/
def Ty.LftsSat (P : Option LftVar → Prop) : Ty → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => Tys.LftsSat P τs
  | .mutBorrow α τ_p τ_c => P α ∧ τ_p.LftsSat P ∧ τ_c.LftsSat P
  | .shrBorrow α τ => P α ∧ τ.LftsSat P
  | .mutLoan α τ => P α ∧ τ.LftsSat P
  | .shrLoan α τ => P α ∧ τ.LftsSat P
  | .resBorrow α τ_p β τ_f => P α ∧ P β ∧ τ_p.LftsSat P ∧ τ_f.LftsSat P
  | .resLoan α τ_p τ_c β τ_f =>
      P α ∧ P β ∧ τ_p.LftsSat P ∧ τ_c.LftsSat P ∧ τ_f.LftsSat P
  | .box τ => τ.LftsSat P
  | .adt _ αs τs => (∀ α ∈ αs, P α) ∧ Tys.LftsSat P τs
  | .cons _ _ _ υs => Tys.LftsSat P υs
  | .bot _ => True
  | .fnPtr _ C τs τ =>
      (∀ a ∈ LftVarConstraint.lifetimes C, P (some (.free a))) ∧
        Tys.LftsSat P τs ∧ τ.LftsSat P
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.LftsSat P ∧ τ₁.LftsSat P
  | .variants _ _ V => Variants.LftsSat P V

/-- `Ty.LftsSat` for every element of a list. Proof-only. -/
def Tys.LftsSat (P : Option LftVar → Prop) : List Ty → Prop
  | [] => True
  | τ :: τs => τ.LftsSat P ∧ Tys.LftsSat P τs

/-- `Ty.LftsSat` for every field of every variant of a set of variants. Proof-only. -/
def Variants.LftsSat (P : Option LftVar → Prop) : List (Option (List Ty)) → Prop
  | [] => True
  | υs? :: V => OptTys.LftsSat P υs? ∧ Variants.LftsSat P V

/-- `Ty.LftsSat` on optional field types. Proof-only. -/
def OptTys.LftsSat (P : Option LftVar → Prop) : Option (List Ty) → Prop
  | none => True
  | some υs => Tys.LftsSat P υs
end

theorem Tys.lftsSat_iff {P : Option LftVar → Prop} {τs : List Ty} :
    Tys.LftsSat P τs ↔ ∀ τ ∈ τs, τ.LftsSat P := by
  induction τs with
  | nil => simp [Tys.LftsSat]
  | cons τ τs ih => simp [Tys.LftsSat, ih]

theorem Variants.lftsSat_iff {P : Option LftVar → Prop} {V : List (Option (List Ty))} :
    Variants.LftsSat P V ↔ ∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.LftsSat P := by
  induction V with
  | nil => simp [Variants.LftsSat]
  | cons υs? V ih =>
      simp only [Variants.LftsSat, ih, List.mem_cons]
      cases υs? with
      | none => simp [OptTys.LftsSat]
      | some υs => simp [OptTys.LftsSat, Tys.lftsSat_iff]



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

/-- The identity lifetime map changes nothing. -/
theorem Ty.mapOptLifetimes_id : ∀ τ : Ty, τ.mapOptLifetimes (fun α => α) = τ := by
  intro τ
  induction τ using Ty.induct with
  | lit | var | symbolic => simp only [Ty.mapOptLifetimes]
  | tuple τs ih =>
      simp only [Ty.mapOptLifetimes]
      rw [List.map_congr_left ih, List.map_id']
  | mutBorrow α τ_p τ_c ihp ihc => simp only [Ty.mapOptLifetimes, LftVar.mapFree_id, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Ty.mapOptLifetimes, LftVar.mapFree_id, ih]
  | box τ ih | bot τ ih => simp only [Ty.mapOptLifetimes, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimes, LftVar.mapFree_id, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Ty.mapOptLifetimes, LftVar.mapFree_id, ihp, ihf]
  | adt T αs τs ih =>
      simp only [Ty.mapOptLifetimes, LftVar.mapFree_id_fun, List.map_id]
      rw [List.map_congr_left ih, List.map_id']
  | cons T n τs υs ihτ ihυ =>
      simp only [Ty.mapOptLifetimes]
      rw [List.map_congr_left ihτ, List.map_congr_left ihυ, List.map_id', List.map_id']
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimes, LftVarConstraint.mapFree_id, ih]
      rw [List.map_congr_left ihs, List.map_id']
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Ty.mapOptLifetimes, ih₀, ih₁]
  | variants T τs V ihτ ihV =>
      rw [Ty.mapOptLifetimes_variants, List.map_congr_left ihτ, List.map_id',
        Variants.map_optMap_id fun υs hm => by rw [List.map_congr_left (ihV υs hm), List.map_id']]

/-- The identity lifetime map changes nothing outside the layout annotations. -/
theorem Ty.mapOptLifetimesNoLayout_id :
    ∀ τ : Ty, τ.mapOptLifetimesNoLayout (fun α => α) = τ := by
  intro τ
  induction τ using Ty.induct with
  | lit | var | symbolic | bot => simp only [Ty.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [Ty.mapOptLifetimesNoLayout]
      rw [List.map_congr_left ih, List.map_id']
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Ty.mapOptLifetimesNoLayout, LftVar.mapFree_id, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Ty.mapOptLifetimesNoLayout, LftVar.mapFree_id, ih]
  | box τ ih => simp only [Ty.mapOptLifetimesNoLayout, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimesNoLayout, LftVar.mapFree_id, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.mapOptLifetimesNoLayout, LftVar.mapFree_id, ihp, ihf]
  | adt T αs τs ih =>
      simp only [Ty.mapOptLifetimesNoLayout, LftVar.mapFree_id_fun, List.map_id]
      rw [List.map_congr_left ih, List.map_id']
  | cons T n τs υs _ ihυ =>
      simp only [Ty.mapOptLifetimesNoLayout]
      rw [List.map_congr_left ihυ, List.map_id']
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimesNoLayout, LftVarConstraint.mapFree_id, ih]
      rw [List.map_congr_left ihs, List.map_id']
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Ty.mapOptLifetimesNoLayout, ih₀, ih₁]
  | variants T τs V _ ihV =>
      rw [Ty.mapOptLifetimesNoLayout_variants,
        Variants.map_optMap_id fun υs hm => by rw [List.map_congr_left (ihV υs hm), List.map_id']]

private theorem killRels_map {Ξ : LftCtx} {F G : Ty → Ty} :
    ∀ {τs : List Ty}, (∀ τ ∈ τs, KillRel Ξ (F τ) (G τ)) →
      KillRels Ξ (τs.map F) (τs.map G)
  | [], _ => trivial
  | τ :: τs, h => ⟨h τ (by simp), killRels_map (fun υ hυ => h υ (by simp [hυ]))⟩

private theorem killRelVs_map {Ξ : LftCtx} {F G : Ty → Ty} :
    ∀ {V : List (Option (List Ty))}, (∀ υs, some υs ∈ V → ∀ υ ∈ υs, KillRel Ξ (F υ) (G υ)) →
      KillRelVs Ξ (V.map (Option.map (List.map F))) (V.map (Option.map (List.map G)))
  | [], _ => trivial
  | none :: _, h =>
      ⟨trivial, killRelVs_map fun υs hυs => h υs (List.mem_cons_of_mem _ hυs)⟩
  | some us :: _, h =>
      ⟨killRels_map (h us List.mem_cons_self),
        killRelVs_map fun υs hυs => h υs (List.mem_cons_of_mem _ hυs)⟩

/-- A lifetime whose free part is live is not changed by `killOpt`. -/
private theorem killOpt_eq_self_of {Ξ : LftCtx} {x : Option LftVar}
    (h : ∀ a, x = some (.free a) → LftLive Ξ a) : Ξ.killOptV x = x := by
  rcases x with _ | (a | b)
  · exact LftCtx.killOptV_none Ξ
  · simp only [LftCtx.killOptV, LftVar.mapFree, LftCtx.endLft_eq_self (α := some a) (LftValid_some.mpr (h a rfl))]
    rfl
  · exact LftCtx.killOptV_bound Ξ b

/-- Two lifetime images of `τ` are related by `KillRel Ξ` when, on the lifetimes
    of `τ` outside its layout annotations, the second map is the first one
    followed by `Ξ.killOpt`. The layout annotations only need equal shapes,
    which lifetime maps preserve. The constraints of a function pointer are
    compared with `end_Ξ` exactly. The first map must send the lifetimes
    satisfying `P` (`∅` included) to `∅` or to lifetimes live in `Ξ`. -/
theorem killRel_mapOpt {Ξ : LftCtx} {P : Option LftVar → Prop}
    {f g h : Option Lifetime → Option Lifetime}
    (hfgh : ∀ α, P α →
      Ξ.killOptV (LftVar.mapFree f α) = LftVar.mapFree h (LftVar.mapFree g α))
    (hP0 : P none)
    (hkeep : ∀ α, P α → ∀ a, LftVar.mapFree f α = some (.free a) → LftLive Ξ a) :
    ∀ τ : Ty, τ.LftsSat P →
      KillRel Ξ (τ.mapOptLifetimes f) ((τ.mapOptLifetimesNoLayout g).mapOptLifetimes h) := by
  intro τ
  induction τ using Ty.induct with
  | lit l => intro _; simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, KillRel]
  | var a => intro _; simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, KillRel]
  | symbolic s l =>
      intro _
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, KillRel, and_self]
  | tuple τs ih =>
      intro hP
      rw [Ty.LftsSat, Tys.lftsSat_iff] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, KillRel, List.map_map]
      exact killRels_map (fun τ hτ => ih τ hτ (hP τ hτ))
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hP
      simp only [Ty.LftsSat] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, KillRel]
      exact ⟨(hfgh α hP.1).symm, ihp hP.2.1, ihc hP.2.2⟩
  | shrBorrow α τ ih =>
      intro hP
      simp only [Ty.LftsSat] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, KillRel]
      exact ⟨(hfgh α hP.1).symm, ih hP.2⟩
  | mutLoan α τ ih =>
      intro hP
      simp only [Ty.LftsSat] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, KillRel]
      exact ⟨(hfgh α hP.1).symm, ih hP.2⟩
  | shrLoan α τ ih =>
      intro hP
      simp only [Ty.LftsSat] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, KillRel]
      exact ⟨(hfgh α hP.1).symm, ih hP.2⟩
  | resLoan α p c β f' ihp ihc ihf =>
      intro hP
      simp only [Ty.LftsSat] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, KillRel]
      exact ⟨(hfgh α hP.1).symm, (hfgh β hP.2.1).symm, ihp hP.2.2.1, ihc hP.2.2.2.1,
        ihf hP.2.2.2.2⟩
  | resBorrow α p β f' ihp ihf =>
      intro hP
      simp only [Ty.LftsSat] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, KillRel]
      exact ⟨(hfgh α hP.1).symm, (hfgh β hP.2.1).symm, ihp hP.2.2.1, ihf hP.2.2.2⟩
  | box τ ih =>
      intro hP
      simp only [Ty.LftsSat] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, KillRel]
      exact ih hP
  | adt T αs τs ih =>
      intro hP
      rw [Ty.LftsSat, Tys.lftsSat_iff] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, KillRel, List.map_map,
        true_and]
      refine ⟨?_, killRels_map (fun τ hτ => ih τ hτ (hP.2 τ hτ))⟩
      exact List.map_congr_left (fun α hα => (hfgh α (hP.1 α hα)).symm)
  | cons T n τs υs _ ihυ =>
      intro hP
      rw [Ty.LftsSat, Tys.lftsSat_iff] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, KillRel, List.map_map,
        true_and]
      refine ⟨List.map_congr_left (fun τ _ => ?_),
        killRels_map (fun υ hυ => ihυ υ hυ (hP υ hυ))⟩
      simp only [Function.comp_apply, Ty.shape_mapOptLifetimes]
  | bot τ _ =>
      intro _
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, KillRel,
        Ty.shape_mapOptLifetimes]
  | fnPtr n C τs τ ihs ih =>
      intro hP
      rw [Ty.LftsSat, Tys.lftsSat_iff] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, KillRel, List.map_map,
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
      rw [LftVarConstraint.mapFree_endLft_eq_self hlive]
      simp only [LftVarConstraint.mapFree, List.map_map]
      refine List.map_congr_left (fun c hc => ?_)
      simp only [Function.comp_apply, (hgood c hc _ (Or.inl rfl)).2,
        (hgood c hc _ (Or.inr rfl)).2]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hP
      simp only [Ty.LftsSat] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, KillRel, true_and]
      exact ⟨ih₀ hP.1, ih₁ hP.2⟩
  | variants T τs V _ ihV =>
      intro hP
      rw [Ty.LftsSat, Variants.lftsSat_iff] at hP
      rw [Ty.mapOptLifetimes_variants, Ty.mapOptLifetimesNoLayout_variants,
        Ty.mapOptLifetimes_variants, Variants.map_optMap_map]
      simp only [KillRel, List.map_map, true_and]
      refine ⟨List.map_congr_left (fun τ _ => ?_),
        killRelVs_map (fun υs hυs υ hυ => ihV υs hυs υ hυ (hP υs hυs υ hυ))⟩
      simp only [Function.comp_apply, Ty.shape_mapOptLifetimes]

/-- `Ty.LC_mapOptLifetimes` for maps outside the layout annotations. -/
theorem Ty.LC_mapOptLifetimesNoLayout (g : Option Lifetime → Option Lifetime) :
    ∀ (τ : Ty) {A : List Nat}, τ.ClosedIn A → (τ.mapOptLifetimesNoLayout g).ClosedIn A := by
  intro τ
  induction τ using Ty.induct with
  | lit _ => intro A h; simpa only [Ty.mapOptLifetimesNoLayout] using h
  | var _ => intro A h; simpa only [Ty.mapOptLifetimesNoLayout] using h
  | tuple τs ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimesNoLayout, Tys.LC_iff, List.mem_map] at h ⊢
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (h τ hτ)
  | mutBorrow _ _ _ ihp ihc =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimesNoLayout] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow _ _ ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimesNoLayout] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ih h.2⟩
  | mutLoan _ _ ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimesNoLayout] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ih h.2⟩
  | shrLoan _ _ ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimesNoLayout] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ih h.2⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimesNoLayout] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ihp h.2.1, ihc h.2.2.1, LftVar.LC_mapFree g h.2.2.2.1,
        ihf h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimesNoLayout] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, ihp h.2.1, LftVar.LC_mapFree g h.2.2.1, ihf h.2.2.2⟩
  | box _ ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimesNoLayout] at h ⊢
      exact ih h
  | adt _ αs τs ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimesNoLayout, Tys.LC_iff, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨α, hα, rfl⟩
        exact LftVar.LC_mapFree g (h.1 α hα)
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ih τ hτ (h.2 τ hτ)
  | cons _ _ τs υs _ ihυ =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimesNoLayout, Tys.LC_iff, List.mem_map] at h ⊢
      refine ⟨h.1, ?_⟩
      rintro _ ⟨υ, hυ, rfl⟩
      exact ihυ υ hυ (h.2 υ hυ)
  | bot _ _ => intro A h; simpa only [Ty.mapOptLifetimesNoLayout] using h
  | fnPtr _ C τs τ ihs ih =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimesNoLayout, LftVarConstraint.mapFree,
        Tys.LC_iff, List.mem_map] at h ⊢
      refine ⟨?_, ?_, ih h.2.2⟩
      · rintro _ ⟨c, hc, rfl⟩
        exact ⟨LftVar.LC_mapFree g (h.1 c hc).1, LftVar.LC_mapFree g (h.1 c hc).2⟩
      · rintro _ ⟨τ', hτ', rfl⟩
        exact ihs τ' hτ' (h.2.1 τ' hτ')
  | symbolic _ _ => intro A h; simpa only [Ty.mapOptLifetimesNoLayout] using h
  | ifThenElse _ _ _ ih₀ ih₁ =>
      intro A h
      simp only [Ty.ClosedIn, Ty.mapOptLifetimesNoLayout] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | variants T τs V _ ihV =>
      intro A h
      rw [Ty.mapOptLifetimesNoLayout_variants]
      simp only [Ty.ClosedIn] at h ⊢
      refine ⟨h.1, Variants.closedIn_iff_tys.mpr fun υs hυs => ?_⟩
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs
      have h₁ := Tys.LC_iff.mp (Variants.closedIn_iff_tys.mp h.2 υs₀ h₀)
      refine Tys.LC_iff.mpr fun υ hυ => ?_
      obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ
      exact ihV υs₀ h₀ υ₀ hυ₀ (h₁ υ₀ hυ₀)

/-- Lifetime maps preserve well-formedness. -/
theorem Ty.wellFormed_mapOptLifetimes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (g : Option Lifetime → Option Lifetime) {τ : Ty} (hw : τ.WellFormed D Δ) :
    (τ.mapOptLifetimes g).WellFormed D Δ :=
  Ty.WellFormed.iff_closed_L.mpr
    ⟨Ty.LC_mapOptLifetimes g τ hw.closed,
      (Ty.WellFormedL.mapOptLifetimes_iff hD τ g hw.closed).mpr hw.toL⟩

/-- Lifetime maps outside the layout annotations preserve well-formedness. -/
theorem Ty.wellFormed_mapOptLifetimesNoLayout {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} (g : Option Lifetime → Option Lifetime) {τ : Ty}
    (hw : τ.WellFormed D Δ) : (τ.mapOptLifetimesNoLayout g).WellFormed D Δ := by
  exact Ty.WellFormed.iff_closed_L.mpr
    ⟨Ty.LC_mapOptLifetimesNoLayout g τ hw.closed,
      (Ty.WellFormedL.mapOptLifetimesNoLayout_iff hD g τ).mpr hw.toL⟩

/-- Moveability only depends on which lifetimes outside the layout annotations
    are `∅`: two lifetime images of `τ` agreeing on that are equally
    moveable. -/
theorem Ty.isMoveable_mapOpt_transport {D : DeclCtx} {Δ : TyVarCtx}
    {P : Option LftVar → Prop} {f g h : Option Lifetime → Option Lifetime}
    (hfgh : ∀ α, P α →
      (LftVar.mapFree f α = none ↔ LftVar.mapFree h (LftVar.mapFree g α) = none)) :
    ∀ τ : Ty, τ.LftsSat P → (τ.mapOptLifetimes f).Moveable D Δ →
      ((τ.mapOptLifetimesNoLayout g).mapOptLifetimes h).Moveable D Δ := by
  have hcl : ∀ α : Option LftVar, LftVar.Closed (LftVar.mapFree f α) →
      LftVar.Closed (LftVar.mapFree h (LftVar.mapFree g α)) := fun α hα =>
    LftVar.LC_mapFree h (LftVar.LC_mapFree g (LftVar.LC_of_mapFree f hα))
  intro τ
  induction τ using Ty.induct with
  | lit l =>
      intro _ _
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, Ty.isMoveable_lit]
  | box τ _ =>
      intro _ _
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, Ty.isMoveable_box]
  | bot τ _ =>
      intro _ _
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, Ty.isMoveable_bot]
  | fnPtr n C τs τ _ _ =>
      intro _ _
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, Ty.isMoveable_fnPtr]
  | symbolic s l =>
      intro _ _
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout,
        Ty.isMoveable_symbolic]
  | mutBorrow α τ_p τ_c _ _ =>
      intro _ hm
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout,
        Ty.isMoveable_mutBorrow] at hm ⊢
      exact hcl α hm
  | shrBorrow α τ _ =>
      intro _ hm
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout,
        Ty.isMoveable_shrBorrow] at hm ⊢
      exact hcl α hm
  | resBorrow α p β f' _ _ =>
      intro _ hm
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout,
        Ty.isMoveable_resBorrow] at hm ⊢
      exact ⟨hcl α hm.1, hcl β hm.2⟩
  | var a =>
      intro _ hm
      simpa only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout,
        Ty.isMoveable_var] using hm
  | tuple τs ih =>
      intro hP hm
      rw [Ty.LftsSat, Tys.lftsSat_iff] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, Ty.isMoveable_tuple,
        List.map_map, List.forall_mem_map, Function.comp_apply] at hm ⊢
      exact fun τ hτ => ih τ hτ (hP τ hτ) (hm τ hτ)
  | mutLoan α τ ih =>
      intro hP hm
      simp only [Ty.LftsSat] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout,
        Ty.isMoveable_mutLoan] at hm ⊢
      exact ⟨(hfgh α hP.1).mp hm.1, ih hP.2 hm.2⟩
  | shrLoan α τ ih =>
      intro hP hm
      simp only [Ty.LftsSat] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout,
        Ty.isMoveable_shrLoan] at hm ⊢
      exact ⟨(hfgh α hP.1).mp hm.1, ih hP.2 hm.2⟩
  | resLoan α p c β f' _ _ ihf =>
      intro hP hm
      simp only [Ty.LftsSat] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout,
        Ty.isMoveable_resLoan] at hm ⊢
      exact ⟨(hfgh α hP.1).mp hm.1, (hfgh β hP.2.1).mp hm.2.1, ihf hP.2.2.2.2 hm.2.2⟩
  | adt T αs τs ih =>
      intro hP hm
      rw [Ty.LftsSat, Tys.lftsSat_iff] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, Ty.isMoveable_adt,
        List.map_map, List.forall_mem_map, Function.comp_apply] at hm ⊢
      obtain ⟨hαs, T_d, C, hd, hC, hlen, hs⟩ := hm
      refine ⟨fun α hα => hcl α (hαs α hα), T_d, C, hd, hC, by simpa using hlen,
        fun j hj hCj => ?_⟩
      have hj' : j < τs.length := by simpa only [List.length_map] using hj
      have hF := hs j (by simpa only [List.length_map] using hj') hCj
      simp only [List.getElem_map, Function.comp_apply] at hF ⊢
      exact ih _ (List.getElem_mem hj') (hP.2 _ (List.getElem_mem hj')) hF
  | cons T n τs υs _ ihυ =>
      intro hP hm
      rw [Ty.LftsSat, Tys.lftsSat_iff] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, Ty.isMoveable_cons,
        List.map_map, List.forall_mem_map, Function.comp_apply] at hm ⊢
      exact fun υ hυ => ihυ υ hυ (hP υ hυ) (hm υ hυ)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hP hm
      simp only [Ty.LftsSat] at hP
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout,
        Ty.isMoveable_ifThenElse] at hm ⊢
      exact ⟨ih₀ hP.1 hm.1, ih₁ hP.2 hm.2⟩
  | variants T τs V _ ihV =>
      intro hP hm
      rw [Ty.LftsSat, Variants.lftsSat_iff] at hP
      rw [Ty.mapOptLifetimes_variants, Ty.isMoveable_variants,
        Variants.forall_mem_map_optMap] at hm
      rw [Ty.mapOptLifetimesNoLayout_variants, Ty.mapOptLifetimes_variants,
        Variants.map_optMap_map, Ty.isMoveable_variants, Variants.forall_mem_map_optMap]
      exact fun υs hυs υ hυ => ihV υs hυs υ hυ (hP υs hυs υ hυ) (hm υs hυs υ hυ)

/-! ### Forgettability along a lifetime map -/

/-- Instantiating a declaration without type variables, with lifetime
    arguments that are not bound (so not shifted under binders), only maps
    lifetimes. -/
theorem mapOptLifetimes_substDecl {F : Finset Lifetime}
    {αs : List (Option LftVar)} (hαs : αs.map (·.map (LftVar.shift 0)) = αs)
    {g k : Option Lifetime → Option Lifetime}
    (hk : ∀ x, (lftDecl F).substLftVar αs (LftVar.mapFree g x) = LftVar.mapFree k x) :
    ∀ τ : Ty, (τ.mapOptLifetimes g).substDecl (lftDecl F) αs [] = τ.mapOptLifetimes k := by
  intro τ
  induction τ using Ty.induct with
  | lit | symbolic => simp only [Ty.mapOptLifetimes, Ty.substDecl]
  | var a => simp [Ty.mapOptLifetimes, Ty.substDecl, lftDecl_tyArg]
  | tuple τs ih =>
      simp only [Ty.mapOptLifetimes, Ty.substDecl, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Ty.mapOptLifetimes, Ty.substDecl, ihp, ihc, hk]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.substDecl, ih, hk]
  | box τ ih | bot τ ih => simp only [Ty.mapOptLifetimes, Ty.substDecl, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimes, Ty.substDecl, ihp, ihc, ihf, hk]
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.mapOptLifetimes, Ty.substDecl, ihp, ihf, hk]
  | adt T βs τs ih =>
      simp only [Ty.mapOptLifetimes, Ty.substDecl, List.map_map, Function.comp_def, hk]
      rw [List.map_congr_left ih]
  | cons T n τs υs ihτ ihυ =>
      simp only [Ty.mapOptLifetimes, Ty.substDecl, List.map_map, Function.comp_def]
      rw [List.map_congr_left ihτ, List.map_congr_left ihυ]
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimes, Ty.substDecl, hαs, List.map_nil, List.map_map,
        Function.comp_def, ih, TypeDecl.substConstraints, LftVarConstraint.mapFree, hk]
      rw [List.map_congr_left ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Ty.mapOptLifetimes, Ty.substDecl, ih₀, ih₁]
  | variants T τs V ihτ ihV =>
      rw [Ty.mapOptLifetimes_variants, Ty.substDecl_variants, Ty.mapOptLifetimes_variants,
        List.map_map, Variants.map_optMap_map]
      congr 1
      · exact List.map_congr_left ihτ
      · exact Variants.map_optMap_congr fun υs hm => List.map_congr_left (ihV υs hm)

/-- **Forgettability along a lifetime map.** If the lifetimes of a type are all
    live in `Ξ` (or `∅`), its forgettability in `Ξ` is transported to `Γ` by
    any lifetime map `σ` sending the constraints of `Ξ` to valid orderings of
    `Γ`. No condition is needed on the dead lifetimes of `Ξ`: the derivation is
    instantiated through a declaration binding only the live lifetimes of `Ξ`,
    which sends every other lifetime to `∅`. -/
theorem Forgettable.mapLive {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ Γ : LftCtx} {inside : Bool} {τ : Ty}
    (g : Option Lifetime → Option Lifetime) (σ : Lifetime → Lifetime)
    (hg : ∀ α a, g α = some a → LftLive Ξ a)
    (hc : ∀ c ∈ Ξ.constraints, LftLe Γ (some (σ c.shorter)) (some (σ c.longer)))
    (ha : (τ.mapOptLifetimes g).WellFormed D Δ)
    (h : Forgettable D Δ Ξ ∅ inside (τ.mapOptLifetimes g)) :
    Forgettable D Δ Γ ∅ inside (τ.mapOptLifetimes (fun α => (g α).map σ)) := by
  let F := Ξ.live
  let αs : List (Option Lifetime) := F.toList.map (fun β => some (σ β))
  have hdead : ∀ {α : Option Lifetime}, LftDead Ξ α →
      LftDead Γ (α.bind ((lftDecl F).lftArg αs)) := by
    intro α hα
    cases hα with
    | emptyDead hdeq =>
        subst hdeq
        exact (.emptyDead rfl)
    | @dead a hdeq hn =>
        subst hdeq
        show LftDead Γ ((lftDecl F).lftArg αs a)
        rw [lftDecl_lftArg_none hn]
        exact (.emptyDead rfl)
  have hlft : LftSubstOk (lftDecl F) αs Ξ Γ := by
    refine ⟨?_, hdead⟩
    intro α β hl
    induction hl with
    | refl he => exact .reflOld (congrArg (·.bind ((lftDecl F).lftArg αs)) he)
    | @assum a b hcon =>
        show LftLe Γ ((lftDecl F).lftArg αs a) ((lftDecl F).lftArg αs b)
        rw [lftDecl_lftArg (σ := σ) (Ξ.liveValid ⟨a, b⟩ hcon).1,
          lftDecl_lftArg (σ := σ) (Ξ.liveValid ⟨a, b⟩ hcon).2]
        exact hc _ hcon
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd => exact .deadLe (hdead hd)
  have hok : SubstOk D Δ Δ (lftDecl F) αs [] Ξ Γ :=
    ⟨hlft, fun a hfa => by rw [lftDecl_tyArg]; exact .var rfl hfa, by simp [lftDecl],
      fun v hv => by simp at hv,
      fun a ha => Or.inr ha⟩
  have hs := Forgettable.substDeclCS (T_d := lftDecl F) (αs := αs) (ρs := []) hD h Γ hok ha
  have hαs : (αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0)) = αs.map LftVar.ofOpt :=
    LftVar.map_map_ofOpt_shift 0 αs
  have hk : ∀ x, (lftDecl F).substLftVar (αs.map LftVar.ofOpt) (LftVar.mapFree g x) =
      LftVar.mapFree (fun α => (g α).map σ) x := by
    have hval : ∀ o : Option Lifetime, (∀ a, o = some a → LftLive Ξ a) →
        (lftDecl F).substLftVar (αs.map LftVar.ofOpt) (LftVar.ofOpt o) =
          LftVar.ofOpt (o.map σ) := by
      intro o ho
      cases o with
      | none => rfl
      | some a =>
          simp only [LftVar.ofOpt, TypeDecl.substLftVar, Option.map_some]
          rw [← TypeDecl.lftArg_map (f := LftVar.ofOpt) rfl, lftDecl_lftArg (ho a rfl)]
          rfl
    intro x
    rcases x with _ | (a | b)
    · exact hval (g none) (hg none)
    · exact hval (g (some a)) (hg (some a))
    · rfl
  rwa [Finset.image_empty, mapOptLifetimes_substDecl hαs hk] at hs

end BorrowCheck.BC

end
