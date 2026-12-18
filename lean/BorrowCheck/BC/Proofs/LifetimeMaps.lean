/-
  BorrowCheck.BC.Proofs.LifetimeMaps — maps of the optional free lifetimes (valid and
  live lifetimes, moveability, symbolic ids), endability of live types, and the
  function pointers reachable through shared subtyping.

  Endability is preserved by a context weakening that kills no lifetime (dead lifetimes of
  the weaker context are already dead): its premises only read deadness, the
  subtyping judgement and the forgettable judgement.
-/
module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.HR.OpenPrelude
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.BC.Proofs.Variance
public import BorrowCheck.BC.Proofs.EndContext
public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.Moveable
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.BC.Proofs.RelocatedDefs

@[expose] public section

namespace BorrowCheck.BC

/-- Every lifetime of a type with valid lifetimes is live. -/
theorem Ty.ValidLifetimes.live_of_mem {Γ : LftCtx} {α : Lifetime}
    (τ : BC.Ty) (h : τ.ValidLifetimes Γ) (hm : α ∈ τ.lifetimes) : BC.LftLive Γ α :=
  Ty.lifetimes_allLive h α hm

/-- A locally closed lifetime under the binders `A` stays locally closed under
    more outer binders. -/
theorem LftVar.ClosedIn.of_prefix {α : Option LftVar} {A : List Nat}
    (B : List Nat) (h : LftVar.ClosedIn A α) : LftVar.ClosedIn (A ++ B) α := by
  rcases α with _ | (a | ⟨d, i⟩)
  · trivial
  · trivial
  · simp only [LftVar.ClosedIn] at h ⊢
    obtain ⟨hd, hi⟩ := h
    exact ⟨by simp only [List.length_append]; omega, by rwa [List.getElem_append_left hd]⟩

/-- The type arguments related by the premises of `SharedSubtype-Adt` have the
    same shapes. -/
theorem TypeDecl.sharedArgs_shape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SharedSubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega))) :
    τs.map Ty.shape = τs'.map Ty.shape := by
  refine List.ext_getElem (by simpa using hlen) fun j hj _ => ?_
  simp only [List.length_map] at hj
  simp only [List.getElem_map]
  exact (hτ j hj).toShape

/-- Mapping the free lifetimes of constraints keeps them locally closed. -/
theorem LftVarConstraint.LC_mapFree {g : Option Lifetime → Option Lifetime} {A : List Nat}
    {C : List LftVarConstraint}
    (h : ∀ c ∈ C, LftVar.ClosedIn A c.shorter ∧ LftVar.ClosedIn A c.longer) :
    ∀ c ∈ LftVarConstraint.mapFree g C, LftVar.ClosedIn A c.shorter ∧ LftVar.ClosedIn A c.longer := by
  intro c hc
  obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hc
  exact ⟨LftVar.LC_mapFree g (h γ hγ).1, LftVar.LC_mapFree g (h γ hγ).2⟩


/-- Valid constraints stay valid along a lifetime map sending valid lifetimes to
    valid lifetimes. -/
theorem LftVarConstraint.AllValid.mapFree {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftValid Γ a → LftValid Γ' (g a))
    {C : List LftVarConstraint} (h : LftVarConstraint.AllValid Γ C) :
    LftVarConstraint.AllValid Γ' (LftVarConstraint.mapFree g C) := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨α, β, rfl, hα, hβ⟩ := h c₀ hc₀
  refine ⟨g α, g β, ?_, hg α hα, hg β hβ⟩
  simp only [LftVar.monadLift_eq_ofOpt, LftVar.mapFree_ofOpt]

/-- `∀ α? ∈ τ, P(α?)` is transported along a lifetime map. -/
theorem Ty.allLifetimes_mapOptLifetimes {P Q : Option LftVar → Prop}
    {g : Option Lifetime → Option Lifetime} (hPQ : ∀ α, P α → Q (LftVar.mapFree g α)) :
    ∀ τ : Ty, τ.allLifetimes P → (τ.mapOptLifetimes g).allLifetimes Q := by
  intro τ
  induction τ using Ty.induct with
  | lit => simp [Ty.mapOptLifetimes, Ty.allLifetimes]
  | var => simp [Ty.mapOptLifetimes, Ty.allLifetimes]
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Ty.mapOptLifetimes, Ty.allLifetimes]
      exact fun ⟨hα, hp, hc⟩ => ⟨hPQ α hα, ihp hp, ihc hc⟩
  | mutLoan α τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.allLifetimes]
      exact fun ⟨hα, h⟩ => ⟨hPQ α hα, ih h⟩
  | shrBorrow α τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.allLifetimes]
      exact fun ⟨hα, h⟩ => ⟨hPQ α hα, ih h⟩
  | shrLoan α τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.allLifetimes]
      exact fun ⟨hα, h⟩ => ⟨hPQ α hα, ih h⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [Ty.mapOptLifetimes, Ty.allLifetimes]
      exact fun ⟨hα, hp, hβ, hf⟩ => ⟨hPQ α hα, ihp hp, hPQ β hβ, ihf hf⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimes, Ty.allLifetimes]
      exact fun ⟨hα, hp, hc, hβ, hf⟩ => ⟨hPQ α hα, ihp hp, ihc hc, hPQ β hβ, ihf hf⟩
  | box τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.allLifetimes]
      exact ih
  | tuple τs ih =>
      simp only [Ty.mapOptLifetimes, Ty.allLifetimes, List.forall_mem_map]
      exact fun h τ hτ => ih τ hτ (h τ hτ)
  | adt T αs τs ih =>
      simp only [Ty.mapOptLifetimes, Ty.allLifetimes, List.forall_mem_map]
      exact fun ⟨hαs, hτs⟩ => ⟨fun α hα => hPQ α (hαs α hα), fun τ hτ => ih τ hτ (hτs τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      simp only [Ty.mapOptLifetimes, Ty.allLifetimes, List.forall_mem_map]
      exact fun h υ hυ => ihυ υ hυ (h υ hυ)
  | bot => simp [Ty.mapOptLifetimes, Ty.allLifetimes]
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimes, Ty.allLifetimes, LftVarConstraint.mapFree,
        List.forall_mem_map]
      exact fun ⟨hC, hτs, hτ⟩ =>
        ⟨fun c hc => ⟨hPQ _ (hC c hc).1, hPQ _ (hC c hc).2⟩,
          fun τ' hτ' => ihs τ' hτ' (hτs τ' hτ'), ih hτ⟩
  | symbolic => simp [Ty.mapOptLifetimes, Ty.allLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.mapOptLifetimes, Ty.allLifetimes]
      exact fun ⟨h₀, h₁⟩ => ⟨ih₀ h₀, ih₁ h₁⟩
  | variants T τs V _ ihV =>
      rw [Ty.mapOptLifetimes_variants]
      simp only [Ty.allLifetimes, Variants.forall_mem_map_optMap]
      exact fun h υs hm υ hυ => ihV υs hm υ hυ (h υs hm υ hυ)

/-- `∀ α? ∈ τ, P(α?)` is transported along a lifetime map leaving layout
    annotations. -/
theorem Ty.allLifetimes_mapOptLifetimesNoLayout {P Q : Option LftVar → Prop}
    {g : Option Lifetime → Option Lifetime} (hPQ : ∀ α, P α → Q (LftVar.mapFree g α)) :
    ∀ τ : Ty, τ.allLifetimes P → (τ.mapOptLifetimesNoLayout g).allLifetimes Q := by
  intro τ
  induction τ using Ty.induct with
  | lit => simp [Ty.mapOptLifetimesNoLayout, Ty.allLifetimes]
  | var => simp [Ty.mapOptLifetimesNoLayout, Ty.allLifetimes]
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.allLifetimes]
      exact fun ⟨hα, hp, hc⟩ => ⟨hPQ α hα, ihp hp, ihc hc⟩
  | mutLoan α τ ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.allLifetimes]
      exact fun ⟨hα, h⟩ => ⟨hPQ α hα, ih h⟩
  | shrBorrow α τ ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.allLifetimes]
      exact fun ⟨hα, h⟩ => ⟨hPQ α hα, ih h⟩
  | shrLoan α τ ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.allLifetimes]
      exact fun ⟨hα, h⟩ => ⟨hPQ α hα, ih h⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.allLifetimes]
      exact fun ⟨hα, hp, hβ, hf⟩ => ⟨hPQ α hα, ihp hp, hPQ β hβ, ihf hf⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.allLifetimes]
      exact fun ⟨hα, hp, hc, hβ, hf⟩ => ⟨hPQ α hα, ihp hp, ihc hc, hPQ β hβ, ihf hf⟩
  | box τ ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.allLifetimes]
      exact ih
  | tuple τs ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.allLifetimes, List.forall_mem_map]
      exact fun h τ hτ => ih τ hτ (h τ hτ)
  | adt T αs τs ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.allLifetimes, List.forall_mem_map]
      exact fun ⟨hαs, hτs⟩ => ⟨fun α hα => hPQ α (hαs α hα), fun τ hτ => ih τ hτ (hτs τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.allLifetimes, List.forall_mem_map]
      exact fun h υ hυ => ihυ υ hυ (h υ hυ)
  | bot => simp [Ty.mapOptLifetimesNoLayout, Ty.allLifetimes]
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.allLifetimes, LftVarConstraint.mapFree,
        List.forall_mem_map]
      exact fun ⟨hC, hτs, hτ⟩ =>
        ⟨fun c hc => ⟨hPQ _ (hC c hc).1, hPQ _ (hC c hc).2⟩,
          fun τ' hτ' => ihs τ' hτ' (hτs τ' hτ'), ih hτ⟩
  | symbolic => simp [Ty.mapOptLifetimesNoLayout, Ty.allLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.allLifetimes]
      exact fun ⟨h₀, h₁⟩ => ⟨ih₀ h₀, ih₁ h₁⟩
  | variants T τs V _ ihV =>
      rw [Ty.mapOptLifetimesNoLayout_variants]
      simp only [Ty.allLifetimes, Variants.forall_mem_map_optMap]
      exact fun h υs hm υ hυ => ihV υs hm υ hυ (h υs hm υ hυ)

/-- Valid lifetimes survive a lifetime map that sends valid lifetimes to valid
    lifetimes (`⊥` annotations and constructor layout arguments are not
    inspected). -/
theorem Ty.ValidLifetimes.mapOpt {Γ Γ' : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftValid Γ a → LftValid Γ' (g a)) :
    ∀ (τ : Ty), τ.ValidLifetimes Γ →
      (τ.mapOptLifetimes g).ValidLifetimes Γ' :=
  Ty.allLifetimes_mapOptLifetimes fun _ hα => LftValid.mapFree hg hα

/-- `Ty.ValidLifetimes.mapOpt` for the map leaving layout annotations. -/
theorem Ty.ValidLifetimes.mapOptNoLayout {Γ Γ' : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftValid Γ a → LftValid Γ' (g a)) :
    ∀ (τ : Ty), τ.ValidLifetimes Γ →
      (τ.mapOptLifetimesNoLayout g).ValidLifetimes Γ' :=
  Ty.allLifetimes_mapOptLifetimesNoLayout fun _ hα => LftValid.mapFree hg hα

/-- Replacing the dead lifetimes of `Ξ` by `∅` keeps the lifetimes valid. -/
theorem Ty.ValidLifetimes.endDead {Γ Γ' Ξ : LftCtx}
    (hmap : ∀ α, LftLive Γ α → LftLive Ξ α → LftLive Γ' α) {τ : Ty}
    (h : τ.ValidLifetimes Γ) : (τ.endDeadLifetimes Ξ).ValidLifetimes Γ' := by
  refine Ty.ValidLifetimes.mapOptNoLayout (fun α hα => ?_) τ h
  by_cases hd : LftDead Ξ α
  · simp only [ite_eq_left hd, LftValid_none]
  · simp only [ite_eq_right hd]
    cases α with
    | none => exact LftValid_none
    | some a =>
        exact LftValid_some.mpr (hmap a (LftValid_some.mp hα)
          (by simpa [LftDead.some_iff] using hd))

/-- Well-formedness only depends on the names of the type-variable context. -/
theorem Ty.WellFormed.names_congr {D : DeclCtx} {Δ Δ' : TyVarCtx}
    (hn : Δ.names = Δ'.names) (v : Ty) :
    v.WellFormed D Δ ↔ v.WellFormed D Δ' :=
  ⟨Ty.WellFormed.names_mono (fun _ h => hn ▸ h) v,
    Ty.WellFormed.names_mono (fun _ h => hn ▸ h) v⟩

/-- Live lifetimes are valid. -/
theorem Ty.LiveLifetimes.allValid {Γ : LftCtx} :
    ∀ (τ : Ty), τ.LiveLifetimes Γ → τ.ValidLifetimes Γ :=
  Ty.allLifetimes_mono fun _ hα => LftLiveOptV.toLftLiveOptV hα

/-- `Γ ⊢ live(τ)` implies `endable(𝒟, Δ, Γ, τ)` for a well-formed `τ`: every
    guard of `endable` asks for a dead (or empty) lifetime, which `live`
    excludes. Well-formedness supplies the declaration lookup of the ADT case.
    This is why `Rv-FnPtr` and `Eval-Call` need no endability premise on their
    type arguments (`doc/BC/11-rvalue.typ`, `doc/BC/14-statements.typ`). -/
theorem Ty.LiveLifetimes.endableRec {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (τ : Ty), τ.WellFormedL D Δ → τ.Closed → τ.LiveLifetimes Γ → τ.Endable D Δ Γ := by
  have hnd : ∀ {α : Option LftVar}, LftVar.Closed α → LftLiveOptV Γ α →
      ¬ LftDead Γ (LftVar.toFree? α) := fun hc h =>
    (LftLiveOptV_ofOpt.mp ((LftVar.ofOpt_toFree?_of_closed hc).symm ▸ h)).not_dead
  intro τ
  induction τ using Ty.induct with
  | lit => exact fun _ _ _ => .lit rfl
  | var => exact fun _ _ _ => .var rfl
  | tuple τs ih =>
      intro hw hc h
      rw [Ty.WellFormedL.tuple_iff] at hw
      rw [Ty.LiveLifetimes_tuple] at h
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
      exact .tuple rfl fun i hi => ih _ (List.getElem_mem hi) (hw _ (List.getElem_mem hi))
        (hc _ (List.getElem_mem hi)) (h _ (List.getElem_mem hi))
  | mutBorrow α τ_p τ_c _ ihc =>
      intro hw hc h
      rw [Ty.WellFormedL.mutBorrow_iff] at hw
      rw [Ty.LiveLifetimes_mutBorrow] at h
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact .mutBorrow (α := LftVar.toFree? α) (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.1]; rfl)
        (fun hd => absurd hd (hnd hc.1 h.1)) (ihc hw.2.2 hc.2.2 h.2.2)
  | shrBorrow α τ _ =>
      intro _ hc _
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact .shrBorrow (α := LftVar.toFree? α) (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.1]; rfl)
  | mutLoan α τ ih =>
      intro hw hc h
      rw [Ty.WellFormedL.mutLoan_iff] at hw
      rw [Ty.LiveLifetimes_mutLoan] at h
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact .mutLoan (α := LftVar.toFree? α) (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.1])
        (ih hw hc.2 h.2)
  | shrLoan α τ ih =>
      intro hw hc h
      rw [Ty.WellFormedL.shrLoan_iff] at hw
      rw [Ty.LiveLifetimes_shrLoan] at h
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact .shrLoan (α := LftVar.toFree? α) (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.1])
        (ih hw hc.2 h.2)
  | resBorrow α τ_p β τ_f ihp _ =>
      intro hw hc h
      rw [Ty.WellFormedL.resBorrow_iff] at hw
      rw [Ty.LiveLifetimes_resBorrow] at h
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact .resBorrow (α := LftVar.toFree? α) (β := LftVar.toFree? β)
        (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.1,
          LftVar.ofOpt_toFree?_of_closed hc.2.2.1]; rfl)
        (ihp hw.2.1 hc.2.1 h.2.2.1) (fun hd => absurd hd (hnd hc.2.2.1 h.2.1))
  | resLoan α τ_p τ_c β τ_f _ ihc ihf =>
      intro hw hc h
      rw [Ty.WellFormedL.resLoan_iff] at hw
      rw [Ty.LiveLifetimes_resLoan] at h
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact .resLoan (α := LftVar.toFree? α) (β := LftVar.toFree? β)
        (by simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_toFree?_of_closed hc.1,
          LftVar.ofOpt_toFree?_of_closed hc.2.2.2.1]; rfl)
        (ihc hw.2.2.2.1 hc.2.2.1 h.2.2.2.1) (ihf hw.2.2.2.2 hc.2.2.2.2 h.2.2.2.2)
        (fun hd => absurd hd (hnd hc.1 h.1))
  | box τ ih =>
      intro hw hc h
      rw [Ty.WellFormedL.box_iff] at hw
      rw [Ty.LiveLifetimes_box] at h
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact .box rfl (ih hw hc h)
  | adt T αs τs ih =>
      intro hw hc h
      obtain ⟨⟨T_d, hT, -, -⟩, hwτ⟩ := Ty.WellFormedL.adt_iff.mp hw
      rw [Ty.LiveLifetimes_adt] at h
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
      have hnp : ¬ AdtLftPending Γ (αs.map LftVar.toFree?) := by
        rintro ⟨i, hi, hd⟩
        simp only [List.length_map] at hi
        simp only [List.getElem_map] at hd
        exact hnd (hc.1 _ (List.getElem_mem hi)) (h.1 _ (List.getElem_mem hi)) hd
      exact .adt (by rw [LftVar.map_ofOpt_toFree?_of_closed hc.1]) hT hnp
        fun j hj _ => ih _ (List.getElem_mem hj) (hwτ _ (List.getElem_mem hj))
          (hc.2 _ (List.getElem_mem hj)) (h.2 _ (List.getElem_mem hj))
  | cons T n τs υs _ ihυ =>
      intro hw hc h
      obtain ⟨-, -, hwυ⟩ := Ty.WellFormedL.cons_iff.mp hw
      rw [Ty.LiveLifetimes_cons] at h
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
      exact .cons rfl fun k hk => ihυ _ (List.getElem_mem hk) (hwυ _ (List.getElem_mem hk))
        (hc.2 _ (List.getElem_mem hk)) (h _ (List.getElem_mem hk))
  | bot => exact fun _ _ _ => .bot rfl
  | symbolic => exact fun _ _ _ => .symbolic rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hw hc h
      rw [Ty.WellFormedL.ifThenElse_iff] at hw
      rw [Ty.LiveLifetimes_ifThenElse] at h
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact .ifThenElse rfl (ih₀ hw.2.1 hc.1 h.1) (ih₁ hw.2.2 hc.2 h.2)
  | fnPtr => exact fun _ _ _ => .fnPtr rfl
  | variants T τs V _ ihV =>
      intro hw hc h
      rw [Ty.LiveLifetimes_variants] at h
      have hwV := (Ty.WellFormedL.variants_iff.mp hw).2.2
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact .variants rfl fun n υs hn k hk =>
        ihV υs (Variants.lookup_mem hn) _ (List.getElem_mem hk)
          (hwV υs (Variants.lookup_mem hn) _ (List.getElem_mem hk))
          (Variants.LC_iff.mp hc.2 υs (Variants.lookup_mem hn) _ (List.getElem_mem hk))
          (h υs (Variants.lookup_mem hn) _ (List.getElem_mem hk))

/-- `Ty.LiveLifetimes.endableRec` from a well-formed type. -/
theorem Ty.LiveLifetimes.endable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (τ : Ty) (hw : τ.WellFormed D Δ) (h : τ.LiveLifetimes Γ) : τ.Endable D Δ Γ :=
  Ty.LiveLifetimes.endableRec τ hw.toL hw.closed h

/-- List version of `Ty.LiveLifetimes.endable`. -/
theorem Tys.LiveLifetimes.endable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τs : List Ty} (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (h : ∀ τ ∈ τs, τ.LiveLifetimes Γ) : Tys.Endable D Δ Γ τs :=
  fun τ hτ => Ty.LiveLifetimes.endable τ (hw τ hτ) (h τ hτ)

/-- A value locally closed under no binder is locally closed under one binder. -/
theorem Ty.LC_single_of_nil {τ : Ty} (h : τ.ClosedIn []) (n : Nat) : τ.ClosedIn [n] := by
  have hlc := Ty.LC_shiftLft τ [] 0 n h
  rwa [Ty.shiftLft_of_LC τ [] 0 h (Nat.le_refl 0)] at hlc



/-- The lifetime arguments of `Eval-Call` and `Rv-FnPtr` (free lifetimes, or
    lifetimes `⟨0, m⟩` with `m < n`) are locally closed under the binder of the
    pointer type. -/
theorem LftVar.LC_of_fnPtrArg {n : Nat} {ℓ : LftVar}
    (h : (∃ α, ℓ = .free α ∧ LftLive Γ α) ∨ (∃ m < n, ℓ = .bound ⟨0, m⟩)) :
    LftVar.ClosedIn [n] (some ℓ) := by
  rcases h with ⟨α, rfl, -⟩ | ⟨m, hm, rfl⟩
  · trivial
  · exact (LftVar.LC_bound_iff [n] ⟨0, m⟩).mpr ⟨n, rfl, hm⟩

/-- The instantiated signature of a declared function. -/
theorem DeclCtx.HasFunDecl.fnSig_eq {D : DeclCtx} {f : String} {f_d : FunDecl}
    (h : D.HasFunDecl f f_d) (γs : List Lifetime) (αs : List (Option Lifetime))
    (τs : List Ty) :
    D.fnSig f γs αs τs = f_d.sig γs αs τs := by
  unfold DeclCtx.fnSig
  rw [h]



/-- At present lifetime arguments, the lifetime substitution of a declaration
    agrees with its binder instantiation. -/
theorem FunDecl.lftSubst_eq_lftArg (f_d : FunDecl) (αs : List Lifetime) (α : Lifetime) :
    f_d.lftSubst αs α = f_d.binders.lftArg (αs.map some) α := by
  simp only [FunDecl.lftSubst, FunDecl.binders, TypeDecl.lftArg,
    List.findIdx?_map, Function.comp_def]
  cases f_d.lifetimes.findIdx? (fun β => β = α) with
  | none => rfl
  | some i =>
      simp only [List.getElem?_map]
      cases αs[i]? with
      | none => rfl
      | some β => rfl



/-- Function pointers, `⊥` and type-level (mutable, shared or reserved) loans
    around them. -/
def Ty.FnReachable : Ty → Prop
  | .fnPtr _ _ _ _ => True
  | .bot _ => True
  | .mutLoan _ τ => τ.FnReachable
  | .shrLoan _ τ => τ.FnReachable
  | .resLoan _ _ _ _ τ_f => τ_f.FnReachable
  | _ => False

@[simp] theorem LftVar.toFree?_monadLift (a : Option Lifetime) :
    LftVar.toFree? (a >>= fun x => pure (LftVar.free x)) = a := by
  rw [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]

/-- The shared views of a function-pointer type, relative to a lifetime
    context: function pointers, `⊥`, and type-level loans around them, where a
    mutable loan is only entered once its lifetime is dead and a reserved loan's
    reservation is dead (so BC cannot enter its current type). -/
def Ty.FnView (Γ : LftCtx) : Ty → Prop
  | .fnPtr _ _ _ _ => True
  | .bot _ => True
  | .mutLoan α τ => LftDead Γ (LftVar.toFree? α) → τ.FnView Γ
  | .shrLoan _ τ => τ.FnView Γ
  | .resLoan α _ _ β τ_f => LftDead Γ (LftVar.toFree? α) ∧ (LftDead Γ (LftVar.toFree? β) → τ_f.FnView Γ)
  | _ => False

/-- The shared views of a function-pointer type `φ` that keep track of the
    shared subtyping relation: as `Ty.FnView`, where every reachable
    function-pointer head is a shared supertype of `φ`. -/
def Ty.FnSubView (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (φ : Ty) : Ty → Prop
  | .fnPtr n C τs τ => SharedSubtype D Δ Γ φ (.fnPtr n C τs τ)
  | .bot _ => True
  | .mutLoan α τ => LftDead Γ (LftVar.toFree? α) → Ty.FnSubView D Δ Γ φ τ
  | .shrLoan _ τ => Ty.FnSubView D Δ Γ φ τ
  | .resLoan α _ _ β τ_f => LftDead Γ (LftVar.toFree? α) ∧ (LftDead Γ (LftVar.toFree? β) → Ty.FnSubView D Δ Γ φ τ_f)
  | _ => False


/-- Copying a function-pointer view yields a function-pointer type that is a
    shared supertype of the viewed function-pointer type. -/
theorem Copy.fnSubView {D D' : DeclCtx} {Δ Δ' : TyVarCtx} {Γ : LftCtx} {φ τ τ' : Ty}
    (hc : Copy D' Δ' τ τ') (hv : Ty.FnSubView D Δ Γ φ τ) :
    (∃ n C τs τ_o, τ' = .fnPtr n C τs τ_o) ∧ SharedSubtype D Δ Γ φ τ' := by
  induction hc with
  | lit hs ht | var hs ht | shrBorrow hs ht | tuple hs ht | symbolic hs ht | ifThenElse hs ht
  | adt hs ht | cons hs ht | variants hs ht =>
      subst hs
      simp only [Ty.FnSubView] at hv
  | shrLoan hs _ ih =>
      subst hs
      exact ih hv
  | fnPtr hs ht =>
      subst hs ht
      exact ⟨⟨_, _, _, _, rfl⟩, hv⟩

/-- Copyability is preserved by a lifetime map sending every lifetime of the type
    to a nonempty one. -/
theorem Copyable.mapOpt {D : DeclCtx} {Δ : TyVarCtx}
    {g : Option Lifetime → Option Lifetime} :
    ∀ {τ : Ty}, Copyable D Δ τ →
      (∀ α ∈ τ.lifetimes, ∃ β, g (some α) = some β) →
      Copyable D Δ (τ.mapOptLifetimes g) := by
  intro τ h
  induction h with
  | lit hv =>
      intro _
      subst hv
      simp only [Ty.mapOptLifetimes]
      exact .lit rfl
  | var hv hc =>
      intro _
      subst hv
      simp only [Ty.mapOptLifetimes]
      exact .var rfl hc
  | @shrBorrow _ α τ₀ hv =>
      intro hg
      subst hv
      obtain ⟨β, hβ⟩ := hg α (by simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?])
      refine .shrBorrow (α := β) (τ := τ₀.mapOptLifetimes g) ?_
      simp [Ty.mapOptLifetimes, LftVar.mapFree, hβ, LftVar.ofOpt]
  | tuple hv _ ih =>
      intro hg
      subst hv
      simp only [Ty.mapOptLifetimes]
      refine .tuple rfl (fun i hi => ?_)
      simp only [List.getElem_map]
      exact ih i (by simpa using hi) (fun α hα => hg α (by
        simp only [Ty.lifetimes]
        exact Tys.mem_foldl_lifetimes (List.getElem_mem _) hα))
  | @shrLoan _ α₀ _ hv _ ih =>
      intro hg
      subst hv
      simp only [Ty.mapOptLifetimes]
      refine .shrLoan (α := g α₀) ?_ (ih (fun α hα => hg α (by
        simp only [Ty.lifetimes, Finset.mem_union]
        exact Or.inr hα)))
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.mapFree_ofOpt]
  | symbolic hv =>
      intro _
      subst hv
      simp only [Ty.mapOptLifetimes]
      exact .symbolic rfl
  | ifThenElse hv _ _ ih₀ ih₁ =>
      intro hg
      subst hv
      simp only [Ty.mapOptLifetimes]
      exact .ifThenElse rfl
        (ih₀ (fun α hα => hg α (by
          simp only [Ty.lifetimes]
          exact Finset.mem_union_left _ hα)))
        (ih₁ (fun α hα => hg α (by
          simp only [Ty.lifetimes]
          exact Finset.mem_union_right _ hα)))
  | fnPtr hv =>
      intro _
      subst hv
      simp only [Ty.mapOptLifetimes]
      exact .fnPtr rfl
  | @adt _ T _ _ αs τs hv hd hC hlen _ ih =>
      intro hg
      subst hv
      have hαs : ∀ α ∈ αs, ∃ β, g (some α) = some β := fun α hα => hg α (by
        simp only [Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
          List.mem_map]
        exact Or.inl ⟨_, ⟨_, ⟨α, hα, rfl⟩, rfl⟩, by simp [LftVar.ofOpt, LftVar.toFree?]⟩)
      refine .adt (αs := αs.map (fun α => (g (some α)).getD α))
        (τs := τs.map (Ty.mapOptLifetimes g)) ?_ hd hC
        (by simpa using hlen) (fun j hj hcj => ?_)
      · simp only [Ty.mapOptLifetimes, List.map_map]
        congr 1
        refine List.map_congr_left (fun α hα => ?_)
        obtain ⟨β, hβ⟩ := hαs α hα
        simp [LftVar.mapFree, LftVar.ofOpt, hβ]
      · simp only [List.getElem_map]
        exact ih j (by simpa using hj) hcj (fun α hα => hg α (by
          simp only [Ty.lifetimes, Finset.mem_union]
          exact Or.inr (Tys.mem_foldl_lifetimes (List.getElem_mem _) hα)))
  | cons hv _ ih =>
      intro hg
      subst hv
      simp only [Ty.mapOptLifetimes]
      refine .cons rfl (fun k hk => ?_)
      simp only [List.getElem_map]
      exact ih k (by simpa using hk) (fun α hα => hg α (by
        simp only [Ty.lifetimes]
        exact Tys.mem_foldl_lifetimes (List.getElem_mem _) hα))
  | variants hv _ ih =>
      intro hg
      subst hv
      rw [Ty.mapOptLifetimes_variants]
      refine .variants rfl fun n υs hn k hk => ?_
      obtain ⟨υs₀, hn₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn
      simp only [List.getElem_map]
      exact ih n υs₀ hn₀ k (by simpa using hk) fun α hα => hg α
        (Ty.mem_lifetimes_variants.mpr ⟨υs₀, Variants.lookup_mem hn₀, _, List.getElem_mem _, hα⟩)

/-- A set of variants is moveable iff all the fields of its variants are. -/
theorem Ty.isMoveable_variants {D : DeclCtx} {Δ : TyVarCtx} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} :
    Ty.Moveable D Δ (.variants T τs V) ↔ ∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.Moveable D Δ := by
  constructor
  · intro h
    cases h with
    | variants heq h =>
        cases heq
        intro υs hm υ hυ
        obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hm
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
        exact h n υs hn k hk
    | _ => cases ‹_ = _›
  · exact fun h => .variants rfl fun n υs hn k hk =>
      h υs (Variants.lookup_mem hn) _ (List.getElem_mem hk)

/-- Moveability is preserved by a lifetime map that fixes `∅`. -/
theorem Ty.Moveable.mapOpt {D : DeclCtx} {Δ : TyVarCtx}
    {g : Option Lifetime → Option Lifetime} (hg : g none = none) :
    ∀ τ : Ty, τ.Moveable D Δ → (τ.mapOptLifetimes g).Moveable D Δ := by
  have hg' : LftVar.mapFree g none = none := by
    simp only [LftVar.mapFree, hg]
    rfl
  intro τ
  induction τ using Ty.induct with
  | lit => intro _; simp only [Ty.mapOptLifetimes, Ty.isMoveable_lit]
  | var => intro h; simpa only [Ty.mapOptLifetimes, Ty.isMoveable_var] using h
  | tuple τs ih =>
      intro h
      simp only [Ty.mapOptLifetimes, Ty.isMoveable_tuple, List.forall_mem_map] at h ⊢
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α =>
      intro h
      simp only [Ty.mapOptLifetimes, Ty.isMoveable_mutBorrow] at h ⊢
      exact LftVar.LC_mapFree g h
  | shrBorrow α =>
      intro h
      simp only [Ty.mapOptLifetimes, Ty.isMoveable_shrBorrow] at h ⊢
      exact LftVar.LC_mapFree g h
  | mutLoan α τ ih =>
      intro h
      simp only [Ty.mapOptLifetimes, Ty.isMoveable_mutLoan] at h ⊢
      exact ⟨by rw [h.1]; exact hg', ih h.2⟩
  | shrLoan α τ ih =>
      intro h
      simp only [Ty.mapOptLifetimes, Ty.isMoveable_shrLoan] at h ⊢
      exact ⟨by rw [h.1]; exact hg', ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Ty.mapOptLifetimes, Ty.isMoveable_resLoan] at h ⊢
      exact ⟨by rw [h.1]; exact hg', by rw [h.2.1]; exact hg', ihf h.2.2⟩
  | resBorrow α p β f =>
      intro h
      simp only [Ty.mapOptLifetimes, Ty.isMoveable_resBorrow] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, LftVar.LC_mapFree g h.2⟩
  | box => intro _; simp only [Ty.mapOptLifetimes, Ty.isMoveable_box]
  | adt T αs τs ih =>
      intro h
      simp only [Ty.mapOptLifetimes, Ty.isMoveable_adt, List.forall_mem_map, List.length_map,
        List.getElem_map] at h ⊢
      obtain ⟨hαs, T_d, C, hd, hC, hlen, hs⟩ := h
      exact ⟨fun α hα => LftVar.LC_mapFree g (hαs α hα), T_d, C, hd, hC, hlen,
        fun j hj hcj => ih _ (List.getElem_mem hj) (hs j hj hcj)⟩
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Ty.mapOptLifetimes, Ty.isMoveable_cons, List.forall_mem_map] at h ⊢
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | bot => intro _; simp only [Ty.mapOptLifetimes, Ty.isMoveable_bot]
  | fnPtr => intro _; simp only [Ty.mapOptLifetimes, Ty.isMoveable_fnPtr]
  | symbolic => intro _; simp only [Ty.mapOptLifetimes, Ty.isMoveable_symbolic]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Ty.mapOptLifetimes, Ty.isMoveable_ifThenElse] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | variants T τs V _ ihV =>
      intro h
      rw [Ty.isMoveable_variants] at h
      rw [Ty.mapOptLifetimes_variants, Ty.isMoveable_variants, Variants.forall_mem_map_optMap]
      exact fun υs hm υ hυ => ihV υs hm υ hυ (h υs hm υ hυ)

/-- `Ty.Moveable.mapOpt` for the map leaving layout annotations. -/
theorem Ty.Moveable.mapOptNoLayout {D : DeclCtx} {Δ : TyVarCtx}
    {g : Option Lifetime → Option Lifetime} (hg : g none = none) :
    ∀ τ : Ty, τ.Moveable D Δ → (τ.mapOptLifetimesNoLayout g).Moveable D Δ := by
  have hg' : LftVar.mapFree g none = none := by
    simp only [LftVar.mapFree, hg]
    rfl
  intro τ
  induction τ using Ty.induct with
  | lit => intro _; simp only [Ty.mapOptLifetimesNoLayout, Ty.isMoveable_lit]
  | var => intro h; simpa only [Ty.mapOptLifetimesNoLayout, Ty.isMoveable_var] using h
  | tuple τs ih =>
      intro h
      simp only [Ty.mapOptLifetimesNoLayout, Ty.isMoveable_tuple, List.forall_mem_map] at h ⊢
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α =>
      intro h
      simp only [Ty.mapOptLifetimesNoLayout, Ty.isMoveable_mutBorrow] at h ⊢
      exact LftVar.LC_mapFree g h
  | shrBorrow α =>
      intro h
      simp only [Ty.mapOptLifetimesNoLayout, Ty.isMoveable_shrBorrow] at h ⊢
      exact LftVar.LC_mapFree g h
  | mutLoan α τ ih =>
      intro h
      simp only [Ty.mapOptLifetimesNoLayout, Ty.isMoveable_mutLoan] at h ⊢
      exact ⟨by rw [h.1]; exact hg', ih h.2⟩
  | shrLoan α τ ih =>
      intro h
      simp only [Ty.mapOptLifetimesNoLayout, Ty.isMoveable_shrLoan] at h ⊢
      exact ⟨by rw [h.1]; exact hg', ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Ty.mapOptLifetimesNoLayout, Ty.isMoveable_resLoan] at h ⊢
      exact ⟨by rw [h.1]; exact hg', by rw [h.2.1]; exact hg', ihf h.2.2⟩
  | resBorrow α p β f =>
      intro h
      simp only [Ty.mapOptLifetimesNoLayout, Ty.isMoveable_resBorrow] at h ⊢
      exact ⟨LftVar.LC_mapFree g h.1, LftVar.LC_mapFree g h.2⟩
  | box => intro _; simp only [Ty.mapOptLifetimesNoLayout, Ty.isMoveable_box]
  | adt T αs τs ih =>
      intro h
      simp only [Ty.mapOptLifetimesNoLayout, Ty.isMoveable_adt, List.forall_mem_map, List.length_map,
        List.getElem_map] at h ⊢
      obtain ⟨hαs, T_d, C, hd, hC, hlen, hs⟩ := h
      exact ⟨fun α hα => LftVar.LC_mapFree g (hαs α hα), T_d, C, hd, hC, hlen,
        fun j hj hcj => ih _ (List.getElem_mem hj) (hs j hj hcj)⟩
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Ty.mapOptLifetimesNoLayout, Ty.isMoveable_cons, List.forall_mem_map] at h ⊢
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | bot => intro _; simp only [Ty.mapOptLifetimesNoLayout, Ty.isMoveable_bot]
  | fnPtr => intro _; simp only [Ty.mapOptLifetimesNoLayout, Ty.isMoveable_fnPtr]
  | symbolic => intro _; simp only [Ty.mapOptLifetimesNoLayout, Ty.isMoveable_symbolic]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Ty.mapOptLifetimesNoLayout, Ty.isMoveable_ifThenElse] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | variants T τs V _ ihV =>
      intro h
      rw [Ty.isMoveable_variants] at h
      rw [Ty.mapOptLifetimesNoLayout_variants, Ty.isMoveable_variants,
          Variants.forall_mem_map_optMap]
      exact fun υs hm υ hυ => ihV υs hm υ hυ (h υs hm υ hυ)

/-- The type-argument lookup commutes with mapping the arguments. -/
private theorem TypeDecl.tyArg_map {T_d : TypeDecl} {τs : List Ty} {e : Ty → Ty}
    {a : String} : T_d.tyArg (τs.map e) a = (T_d.tyArg τs a).map e := by
  cases h : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, h]
  | some j => simp [TypeDecl.tyArg, h, List.getElem?_map]

/-- A layout-preserving lifetime map commutes with shifting. -/
theorem Ty.mapOptLifetimesNoLayout_shiftLft (g : Option Lifetime → Option Lifetime)
    (τ : Ty) : ∀ c, (τ.shiftLft c).mapOptLifetimesNoLayout g =
      (τ.mapOptLifetimesNoLayout g).shiftLft c := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ c, (τ.shiftLft c).mapOptLifetimesNoLayout g =
      (τ.mapOptLifetimesNoLayout g).shiftLft c)
    (motive_2 := fun τs => ∀ c, (τs.map (Ty.shiftLft c)).map (Ty.mapOptLifetimesNoLayout g) =
      (τs.map (Ty.mapOptLifetimesNoLayout g)).map (Ty.shiftLft c))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ c, (υs.map (Ty.shiftLft c)).map
                            (Ty.mapOptLifetimesNoLayout g) =
      (υs.map (Ty.mapOptLifetimesNoLayout g)).map (Ty.shiftLft c))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ c, (υs.map (Ty.shiftLft c)).map
                              (Ty.mapOptLifetimesNoLayout g) =
      (υs.map (Ty.mapOptLifetimesNoLayout g)).map (Ty.shiftLft c))
    (t := τ)
  case lit | var | symbolic =>
    intros
    simp only [Ty.shiftLft, Ty.mapOptLifetimesNoLayout]
  case tuple =>
    intro τs ih c
    simp only [Ty.shiftLft, Ty.mapOptLifetimesNoLayout, ih]
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Ty.shiftLft, Ty.mapOptLifetimesNoLayout, ihp, ihq, LftVar.mapFree_map_shift]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih c
    simp only [Ty.shiftLft, Ty.mapOptLifetimesNoLayout, ih, LftVar.mapFree_map_shift]
  case box =>
    intro τ ih c
    simp only [Ty.shiftLft, Ty.mapOptLifetimesNoLayout, ih]
  case bot =>
    intro τ _ c
    simp only [Ty.shiftLft, Ty.mapOptLifetimesNoLayout]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Ty.shiftLft, Ty.mapOptLifetimesNoLayout, ihp, ihf, LftVar.mapFree_map_shift]
  case resLoan =>
    intro α p q β f ihp ihq ihf c
    simp only [Ty.shiftLft, Ty.mapOptLifetimesNoLayout, ihp, ihq, ihf,
      LftVar.mapFree_map_shift]
  case adt =>
    intro T αs τs ih c
    simp only [Ty.shiftLft, Ty.mapOptLifetimesNoLayout, ih, List.map_map,
      Function.comp_def, LftVar.mapFree_map_shift]
  case cons =>
    intro T n τs υs _ ihυ c
    simp only [Ty.shiftLft, Ty.mapOptLifetimesNoLayout, ihυ]
  case fnPtr =>
    intro n C τs τ ihs ih c
    simp only [Ty.shiftLft, Ty.mapOptLifetimesNoLayout, ihs, ih, LftVarConstraint.shift,
      LftVarConstraint.mapFree, List.map_map, Function.comp_def, LftVar.mapFree_map_shift]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ c
    simp only [Ty.shiftLft, Ty.mapOptLifetimesNoLayout, ih₀, ih₁]
  case variants =>
    intro T τs V _ ihV c
    rw [Ty.shiftLft_variants, Ty.mapOptLifetimesNoLayout_variants,
      Ty.mapOptLifetimesNoLayout_variants, Ty.shiftLft_variants]
    congr 1
    exact Variants.map_optMap_comm fun υs hm => ihV υs hm c
  case nil => intro c; rfl
  case cons =>
    intro τ τs ih ihs c
    simp only [List.map_cons, ih, ihs]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- Transport of a pointwise property along index-wise related lists. -/
theorem List.forall_mem_of_getElem_rel {α β : Type} {P : α → Prop} {Q : β → Prop}
    {xs : List α} {ys : List β} (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), P xs[i] → Q (ys[i]'(hlen ▸ hi)))
    (hx : ∀ x ∈ xs, P x) : ∀ y ∈ ys, Q y := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have hi' : i < xs.length := by omega
  exact h i hi' (hx _ (List.getElem_mem hi'))

/-- Two types related by a lifetime map `g`, read everywhere except in the
    layout annotations (the type of a bottom and the type arguments of a
    constructor application), which are unconstrained. Proof-only. -/
inductive Ty.LftMapRel (g : Option Lifetime → Option Lifetime) : Ty → Ty → Prop
  | lit (l : Literal.Ty) : LftMapRel g (.lit l) (.lit l)
  | var (a : String) : LftMapRel g (.var a) (.var a)
  | symbolic (s : SymbolicId) (l : Literal.Ty) : LftMapRel g (.symbolic s l) (.symbolic s l)
  | tuple {τs τs' : List Ty} (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), LftMapRel g τs[i] (τs'[i]'(hlen ▸ hi))) :
      LftMapRel g (.tuple τs) (.tuple τs')
  | mutBorrow {α : Option LftVar} {p c p' c' : Ty} :
      LftMapRel g p p' → LftMapRel g c c' →
      LftMapRel g (.mutBorrow α p c) (.mutBorrow (LftVar.mapFree g α) p' c')
  | shrBorrow {α : Option LftVar} {τ τ' : Ty} :
      LftMapRel g τ τ' → LftMapRel g (.shrBorrow α τ) (.shrBorrow (LftVar.mapFree g α) τ')
  | mutLoan {α : Option LftVar} {τ τ' : Ty} :
      LftMapRel g τ τ' → LftMapRel g (.mutLoan α τ) (.mutLoan (LftVar.mapFree g α) τ')
  | shrLoan {α : Option LftVar} {τ τ' : Ty} :
      LftMapRel g τ τ' → LftMapRel g (.shrLoan α τ) (.shrLoan (LftVar.mapFree g α) τ')
  | resBorrow {α β : Option LftVar} {p f p' f' : Ty} :
      LftMapRel g p p' → LftMapRel g f f' →
      LftMapRel g (.resBorrow α p β f)
        (.resBorrow (LftVar.mapFree g α) p' (LftVar.mapFree g β) f')
  | resLoan {α β : Option LftVar} {p c f p' c' f' : Ty} :
      LftMapRel g p p' → LftMapRel g c c' → LftMapRel g f f' →
      LftMapRel g (.resLoan α p c β f)
        (.resLoan (LftVar.mapFree g α) p' c' (LftVar.mapFree g β) f')
  | box {τ τ' : Ty} : LftMapRel g τ τ' → LftMapRel g (.box τ) (.box τ')
  | adt {T : String} {αs : List (Option LftVar)} {τs τs' : List Ty}
      (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), LftMapRel g τs[i] (τs'[i]'(hlen ▸ hi))) :
      LftMapRel g (.adt T αs τs) (.adt T (αs.map (LftVar.mapFree g)) τs')
  | cons {T : String} {n : Nat} {τs τs₂ υs υs' : List Ty}
      (hlen : υs.length = υs'.length)
      (h : ∀ i (hi : i < υs.length), LftMapRel g υs[i] (υs'[i]'(hlen ▸ hi))) :
      LftMapRel g (.cons T n τs υs) (.cons T n τs₂ υs')
  | bot {τ τ' : Ty} : LftMapRel g (.bot τ) (.bot τ')
  | fnPtr {n : Nat} {C : List LftVarConstraint} {τs τs' : List Ty} {τ τ' : Ty}
      (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), LftMapRel g τs[i] (τs'[i]'(hlen ▸ hi))) :
      LftMapRel g τ τ' →
      LftMapRel g (.fnPtr n C τs τ) (.fnPtr n (LftVarConstraint.mapFree g C) τs' τ')
  | ifThenElse {s : SymbolicId} {τ₀ τ₁ τ'₀ τ'₁ : Ty} :
      LftMapRel g τ₀ τ'₀ → LftMapRel g τ₁ τ'₁ →
      LftMapRel g (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ'₀ τ'₁)
  | variants {T : String} {τs τs₂ : List Ty} {V V' : List (Option (List Ty))}
      (hlen : V.length = V'.length)
      (hnone : ∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none)
      (hlenυ : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
        υs.length = υs'.length)
      (h : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length), LftMapRel g υs[k] υs'[k]) :
      LftMapRel g (.variants T τs V) (.variants T τs₂ V')

/-- `Ty.LftMapRel.variants` between two images of a set of variants. -/
theorem Ty.LftMapRel.variants_map {g : Option Lifetime → Option Lifetime} {f₁ f₂ : Ty → Ty}
    {T : String} {τs τs₂ : List Ty} {V : List (Option (List Ty))}
    (h : ∀ υs, some υs ∈ V → ∀ υ ∈ υs, Ty.LftMapRel g (f₁ υ) (f₂ υ)) :
    Ty.LftMapRel g (.variants T τs (V.map (Option.map (List.map f₁))))
      (.variants T τs₂ (V.map (Option.map (List.map f₂)))) := by
  refine .variants (by simp) (fun n => by
      rw [Variants.lookup_map_optMap_eq_none, Variants.lookup_map_optMap_eq_none])
    (fun n υs υs' h₁ h₂ => ?_) (fun n υs υs' h₁ h₂ k hk hk' => ?_)
  · obtain ⟨υs₁, e₁, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₁
    obtain ⟨υs₂, e₂, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₂
    obtain rfl := Option.some.inj (e₁.symm.trans e₂)
    simp
  · obtain ⟨υs₁, e₁, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₁
    obtain ⟨υs₂, e₂, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₂
    obtain rfl := Option.some.inj (e₁.symm.trans e₂)
    simp only [List.getElem_map]
    exact h _ (Variants.lookup_mem e₁) _ (List.getElem_mem _)

/-- The layout-preserving lifetime map is an instance of the relation. -/
theorem Ty.LftMapRel.noLayout (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Ty, Ty.LftMapRel g τ (τ.mapOptLifetimesNoLayout g) := by
  intro τ
  induction τ using Ty.induct with
  | lit l => simpa only [Ty.mapOptLifetimesNoLayout] using Ty.LftMapRel.lit l
  | var a => simpa only [Ty.mapOptLifetimesNoLayout] using Ty.LftMapRel.var a
  | symbolic s l => simpa only [Ty.mapOptLifetimesNoLayout] using Ty.LftMapRel.symbolic s l
  | tuple τs ih =>
      simp only [Ty.mapOptLifetimesNoLayout]
      exact .tuple (by simp) (fun i hi => by
        simpa only [List.getElem_map] using ih _ (List.getElem_mem hi))
  | mutBorrow α p c ihp ihc =>
      simp only [Ty.mapOptLifetimesNoLayout]
      exact .mutBorrow ihp ihc
  | shrBorrow α τ ih => simp only [Ty.mapOptLifetimesNoLayout]; exact .shrBorrow ih
  | mutLoan α τ ih => simp only [Ty.mapOptLifetimesNoLayout]; exact .mutLoan ih
  | shrLoan α τ ih => simp only [Ty.mapOptLifetimesNoLayout]; exact .shrLoan ih
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimesNoLayout]
      exact .resLoan ihp ihc ihf
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.mapOptLifetimesNoLayout]
      exact .resBorrow ihp ihf
  | box τ ih => simp only [Ty.mapOptLifetimesNoLayout]; exact .box ih
  | adt T αs τs ih =>
      simp only [Ty.mapOptLifetimesNoLayout]
      exact .adt (by simp) (fun i hi => by
        simpa only [List.getElem_map] using ih _ (List.getElem_mem hi))
  | cons T n τs υs _ ihυ =>
      simp only [Ty.mapOptLifetimesNoLayout]
      exact .cons (by simp) (fun i hi => by
        simpa only [List.getElem_map] using ihυ _ (List.getElem_mem hi))
  | bot τ _ => simp only [Ty.mapOptLifetimesNoLayout]; exact .bot
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimesNoLayout]
      exact .fnPtr (by simp) (fun i hi => by
        simpa only [List.getElem_map] using ihs _ (List.getElem_mem hi)) ih
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.mapOptLifetimesNoLayout]
      exact .ifThenElse ih₀ ih₁
  | variants T τs V _ ihV =>
      rw [Ty.mapOptLifetimesNoLayout_variants]
      simpa using Ty.LftMapRel.variants_map (f₁ := id) (τs := τs) (τs₂ := τs) (T := T) ihV

/-- Instantiating a lifetime with mapped arguments is mapping the instantiation,
    when the map fixes `∅`. -/
theorem TypeDecl.substLftVar_mapFree {T_d : TypeDecl} {αs : List (Option LftVar)}
    {g : Option Lifetime → Option Lifetime} (hg : g none = none) (a : Option LftVar) :
    T_d.substLftVar (αs.map (LftVar.mapFree g)) a = LftVar.mapFree g (T_d.substLftVar αs a) := by
  have h0 : LftVar.mapFree g none = none := by
    simp [LftVar.mapFree, hg, LftVar.ofOpt]
  rcases a with _ | (α | b)
  · exact h0.symm
  · exact (TypeDecl.lftArg_map (f := LftVar.mapFree g) h0).symm
  · rfl

/-- Instantiating a declared type with mapped arguments is related to the
    original instantiation. -/
theorem Ty.LftMapRel.substDecl {g : Option Lifetime → Option Lifetime} (hg : g none = none)
    {T_d : TypeDecl} (τ : Ty) :
    ∀ (αs : List (Option LftVar)) (τs : List Ty), Ty.LftMapRel g (τ.substDecl T_d αs τs)
      (τ.substDecl T_d (αs.map (LftVar.mapFree g)) (τs.map (Ty.mapOptLifetimesNoLayout g))) := by
  have hopt := fun αs => TypeDecl.substLftVar_mapFree (T_d := T_d) (αs := αs) hg
  induction τ using Ty.induct with
  | lit l => intros; simpa only [Ty.substDecl] using Ty.LftMapRel.lit (g := g) l
  | symbolic s l =>
      intros
      simpa only [Ty.substDecl] using Ty.LftMapRel.symbolic (g := g) s l
  | var a =>
      intro αs τs
      simp only [Ty.substDecl, TypeDecl.tyArg_map]
      cases T_d.tyArg τs a with
      | none => exact .var a
      | some τ_j => exact Ty.LftMapRel.noLayout g τ_j
  | tuple vs ih =>
      intro αs τs
      simp only [Ty.substDecl]
      exact .tuple (by simp) (fun i hi => by
        have hi' : i < vs.length := by simpa using hi
        simpa only [List.getElem_map] using ih _ (List.getElem_mem hi') αs τs)
  | mutBorrow a p c ihp ihc =>
      intro αs τs
      simp only [Ty.substDecl, hopt]
      exact .mutBorrow (ihp αs τs) (ihc αs τs)
  | shrBorrow a τ ih =>
      intro αs τs
      simp only [Ty.substDecl, hopt]
      exact .shrBorrow (ih αs τs)
  | mutLoan a τ ih =>
      intro αs τs
      simp only [Ty.substDecl, hopt]
      exact .mutLoan (ih αs τs)
  | shrLoan a τ ih =>
      intro αs τs
      simp only [Ty.substDecl, hopt]
      exact .shrLoan (ih αs τs)
  | resLoan a p c b f ihp ihc ihf =>
      intro αs τs
      simp only [Ty.substDecl, hopt]
      exact .resLoan (ihp αs τs) (ihc αs τs) (ihf αs τs)
  | resBorrow a p b f ihp ihf =>
      intro αs τs
      simp only [Ty.substDecl, hopt]
      exact .resBorrow (ihp αs τs) (ihf αs τs)
  | box τ ih =>
      intro αs τs
      simp only [Ty.substDecl]
      exact .box (ih αs τs)
  | bot τ _ => intros; simp only [Ty.substDecl]; exact .bot
  | adt U βs υs ih =>
      intro αs τs
      simp only [Ty.substDecl]
      have hβ : βs.map (T_d.substLftVar (αs.map (LftVar.mapFree g))) =
          (βs.map (T_d.substLftVar αs)).map (LftVar.mapFree g) := by
        simp only [List.map_map, Function.comp_def]
        exact List.map_congr_left (fun b _ => hopt αs b)
      rw [hβ]
      exact .adt (by simp) (fun i hi => by
        have hi' : i < υs.length := by simpa using hi
        simpa only [List.getElem_map] using ih _ (List.getElem_mem hi') αs τs)
  | cons U n υs ws _ ihw =>
      intro αs τs
      simp only [Ty.substDecl]
      exact .cons (by simp) (fun i hi => by
        have hi' : i < ws.length := by simpa using hi
        simpa only [List.getElem_map] using ihw _ (List.getElem_mem hi') αs τs)
  | fnPtr n C vs τ ihs ih =>
      intro αs τs
      have hα : (αs.map (LftVar.mapFree g)).map (·.map (LftVar.shift 0)) =
          (αs.map (·.map (LftVar.shift 0))).map (LftVar.mapFree g) := by
        simp only [List.map_map, Function.comp_def, LftVar.mapFree_map_shift]
      have hτ : (τs.map (Ty.mapOptLifetimesNoLayout g)).map (Ty.shiftLft 0) =
          (τs.map (Ty.shiftLft 0)).map (Ty.mapOptLifetimesNoLayout g) := by
        simp only [List.map_map, Function.comp_def, Ty.mapOptLifetimesNoLayout_shiftLft]
      have hC : ∀ αs' : List (Option LftVar),
          T_d.substConstraints (αs'.map (LftVar.mapFree g)) C =
            LftVarConstraint.mapFree g (T_d.substConstraints αs' C) := by
        intro αs'
        simp only [TypeDecl.substConstraints, LftVarConstraint.mapFree, List.map_map,
          Function.comp_def, hopt]
      simp only [Ty.substDecl, hα, hτ, hC]
      exact .fnPtr (by simp) (fun i hi => by
        have hi' : i < vs.length := by simpa using hi
        simpa only [List.getElem_map] using ihs _ (List.getElem_mem hi') _ _) (ih _ _)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro αs τs
      simp only [Ty.substDecl]
      exact .ifThenElse (ih₀ αs τs) (ih₁ αs τs)
  | variants U υs V _ ihV =>
      intro αs τs
      rw [Ty.substDecl_variants, Ty.substDecl_variants]
      exact Ty.LftMapRel.variants_map fun ws hm w hw => ihV ws hm w hw αs τs





/-- Composition of layout-preserving lifetime maps. -/
theorem Ty.mapOptLifetimesNoLayout_comp (g₁ g₂ : Option Lifetime → Option Lifetime) :
    ∀ τ : Ty, (τ.mapOptLifetimesNoLayout g₁).mapOptLifetimesNoLayout g₂ =
      τ.mapOptLifetimesNoLayout (g₂ ∘ g₁) := by
  intro τ
  induction τ using Ty.induct with
  | lit | var | symbolic | bot => simp only [Ty.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [Ty.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      exact List.map_congr_left ih
  | mutBorrow α p c ihp ihc =>
      simp only [Ty.mapOptLifetimesNoLayout, ihp, ihc, LftVar.mapFree_mapFree]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Ty.mapOptLifetimesNoLayout, ih, LftVar.mapFree_mapFree]
  | box τ ih => simp only [Ty.mapOptLifetimesNoLayout, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimesNoLayout, ihp, ihc, ihf, LftVar.mapFree_mapFree]
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.mapOptLifetimesNoLayout, ihp, ihf, LftVar.mapFree_mapFree]
  | adt T αs τs ih =>
      simp only [Ty.mapOptLifetimesNoLayout, List.map_map, Function.comp_def,
        LftVar.mapFree_mapFree]
      congr 1
      exact List.map_congr_left ih
  | cons T n τs υs _ ihυ =>
      simp only [Ty.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      exact List.map_congr_left ihυ
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimesNoLayout, LftVarConstraint.mapFree, List.map_map,
        Function.comp_def, LftVar.mapFree_mapFree, ih]
      congr 1
      exact List.map_congr_left ihs
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Ty.mapOptLifetimesNoLayout, ih₀, ih₁]
  | variants T τs V _ ihV =>
      rw [Ty.mapOptLifetimesNoLayout_variants, Ty.mapOptLifetimesNoLayout_variants,
        Ty.mapOptLifetimesNoLayout_variants, Variants.map_optMap_map]
      congr 1
      exact Variants.map_optMap_congr fun υs hm => List.map_congr_left (ihV υs hm)

/-- The free lifetimes of the endpoints of a member constraint are live. -/
theorem LftVarConstraint.freeLive_of_mem {Γ : LftCtx} {C : List LftVarConstraint}
    (h : ∀ α ∈ LftVarConstraint.lifetimes C, LftLive Γ α) {c : LftVarConstraint}
    (hc : c ∈ C) : (∀ α ∈ LftVar.freeLifetimes c.shorter, LftLive Γ α) ∧
      ∀ α ∈ LftVar.freeLifetimes c.longer, LftLive Γ α :=
  ⟨fun α hα => h α (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hα⟩),
    fun α hα => h α (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hα⟩)⟩

/-- A layout-preserving lifetime map fixing every lifetime satisfying `P` fixes
    a type all of whose lifetimes satisfy `P`. -/
theorem Ty.mapOptLifetimesNoLayout_eq_self_of_allLifetimes {P : Option LftVar → Prop}
    {g : Option Lifetime → Option Lifetime} (hP : ∀ α, P α → LftVar.mapFree g α = α) :
    ∀ (τ : Ty), τ.allLifetimes P → τ.mapOptLifetimesNoLayout g = τ := by
  have hlist : ∀ (τs : List Ty),
      (∀ τ ∈ τs, τ.mapOptLifetimesNoLayout g = τ) →
      τs.map (Ty.mapOptLifetimesNoLayout g) = τs := fun τs h =>
    (List.map_congr_left h).trans (List.map_id _)
  intro τ
  induction τ using Ty.induct with
  | lit => simp [Ty.mapOptLifetimesNoLayout]
  | var => simp [Ty.mapOptLifetimesNoLayout]
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Ty.allLifetimes]
      rintro ⟨hα, hp, hc⟩
      simp only [Ty.mapOptLifetimesNoLayout, hP α hα, ihp hp, ihc hc]
  | mutLoan α τ ih =>
      simp only [Ty.allLifetimes]
      rintro ⟨hα, h⟩
      simp only [Ty.mapOptLifetimesNoLayout, hP α hα, ih h]
  | shrBorrow α τ ih =>
      simp only [Ty.allLifetimes]
      rintro ⟨hα, h⟩
      simp only [Ty.mapOptLifetimesNoLayout, hP α hα, ih h]
  | shrLoan α τ ih =>
      simp only [Ty.allLifetimes]
      rintro ⟨hα, h⟩
      simp only [Ty.mapOptLifetimesNoLayout, hP α hα, ih h]
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [Ty.allLifetimes]
      rintro ⟨hα, hp, hβ, hf⟩
      simp only [Ty.mapOptLifetimesNoLayout, hP α hα, ihp hp, hP β hβ, ihf hf]
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [Ty.allLifetimes]
      rintro ⟨hα, hp, hc, hβ, hf⟩
      simp only [Ty.mapOptLifetimesNoLayout, hP α hα, ihp hp, ihc hc, hP β hβ, ihf hf]
  | box τ ih =>
      simp only [Ty.allLifetimes]
      intro h
      simp only [Ty.mapOptLifetimesNoLayout, ih h]
  | tuple τs ih =>
      simp only [Ty.allLifetimes]
      intro h
      simp only [Ty.mapOptLifetimesNoLayout, hlist τs fun τ hτ => ih τ hτ (h τ hτ)]
  | adt T αs τs ih =>
      simp only [Ty.allLifetimes]
      rintro ⟨hαs, hτs⟩
      simp only [Ty.mapOptLifetimesNoLayout, hlist τs fun τ hτ => ih τ hτ (hτs τ hτ),
        (List.map_congr_left fun α hα => hP α (hαs α hα)).trans (List.map_id _)]
  | cons T n τs υs _ ihυ =>
      simp only [Ty.allLifetimes]
      intro h
      simp only [Ty.mapOptLifetimesNoLayout, hlist υs fun υ hυ => ihυ υ hυ (h υ hυ)]
  | bot => simp [Ty.mapOptLifetimesNoLayout]
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.allLifetimes]
      rintro ⟨hC, hτs, hτ⟩
      have hCeq : LftVarConstraint.mapFree g C = C :=
        (List.map_congr_left fun c hc => by
          rw [hP _ (hC c hc).1, hP _ (hC c hc).2]
          rfl).trans (List.map_id _)
      simp only [Ty.mapOptLifetimesNoLayout, hCeq, hlist τs fun τ' hτ' => ihs τ' hτ' (hτs τ' hτ'),
        ih hτ]
  | symbolic => simp [Ty.mapOptLifetimesNoLayout]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.allLifetimes]
      rintro ⟨h₀, h₁⟩
      simp only [Ty.mapOptLifetimesNoLayout, ih₀ h₀, ih₁ h₁]
  | variants T τs V _ ihV =>
      simp only [Ty.allLifetimes]
      intro h
      rw [Ty.mapOptLifetimesNoLayout_variants, Variants.map_optMap_id fun υs hm =>
        hlist υs fun υ hυ => ihV υs hm υ hυ (h υs hm υ hυ)]

/-- A layout-preserving lifetime map fixing every valid lifetime fixes a type
    with valid lifetimes. -/
theorem Ty.mapOptLifetimesNoLayout_eq_self {Γ : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftValid Γ a → g a = a) :
    ∀ (τ : Ty), τ.ValidLifetimes Γ → τ.mapOptLifetimesNoLayout g = τ := by
  refine Ty.mapOptLifetimesNoLayout_eq_self_of_allLifetimes fun α hα => ?_
  rcases α with _ | (a | b)
  · simp only [LftVar.mapFree, hg none LftValid_none, LftVar.ofOpt, Option.map_none]
  · simp only [LftVar.mapFree, hg (some a) (LftValid_some.mpr (LftValidV_free.mp hα)),
      LftVar.ofOpt, Option.map_some]
  · rfl

/-- A layout-preserving map after a full lifetime map commutes, when the two
    lifetime maps commute. -/
theorem Ty.mapOptLifetimesNoLayout_mapOpt {g₁ g₂ h : Option Lifetime → Option Lifetime}
    (hc : ∀ α, g₂ (h α) = h (g₁ α)) :
    ∀ τ : Ty, (τ.mapOptLifetimes h).mapOptLifetimesNoLayout g₂ =
      (τ.mapOptLifetimesNoLayout g₁).mapOptLifetimes h := by
  have hf : ∀ α : Option LftVar,
      LftVar.mapFree g₂ (LftVar.mapFree h α) = LftVar.mapFree h (LftVar.mapFree g₁ α) := by
    intro α
    simp only [LftVar.mapFree_mapFree]
    exact congrArg (fun k => LftVar.mapFree k α) (funext hc)
  intro τ
  induction τ using Ty.induct with
  | lit | var | symbolic => simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout]
  | bot τ _ => simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      exact List.map_congr_left ih
  | mutBorrow α p c ihp ihc =>
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, ihp, ihc, hf]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, ih, hf]
  | box τ ih => simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, ihp, ihc, ihf, hf]
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, ihp, ihf, hf]
  | adt T αs τs ih =>
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      · exact List.map_congr_left (fun α _ => hf α)
      · exact List.map_congr_left ih
  | cons T n τs υs _ ihυ =>
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      exact List.map_congr_left ihυ
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, LftVarConstraint.mapFree,
        List.map_map, Function.comp_def, hf, ih]
      congr 1
      exact List.map_congr_left ihs
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.mapOptLifetimes, Ty.mapOptLifetimesNoLayout, ih₀, ih₁]
  | variants T τs V _ ihV =>
      rw [Ty.mapOptLifetimes_variants, Ty.mapOptLifetimesNoLayout_variants,
        Ty.mapOptLifetimesNoLayout_variants, Ty.mapOptLifetimes_variants]
      congr 1
      exact Variants.map_optMap_comm fun υs hm => by
        simp only [List.map_map]
        exact List.map_congr_left (ihV υs hm)

/-- Mapping a symbol-preserving function over a list preserves the folded
    symbolic ids. -/
theorem Tys.foldl_symbolicIds_map {h : Ty → Ty} :
    ∀ (τs : List Ty) (acc : Finset SymbolicId), (∀ τ ∈ τs, (h τ).symbolicIds = τ.symbolicIds) →
      (τs.map h).foldl (fun acc τ => acc ∪ τ.symbolicIds) acc =
        τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) acc := by
  intro τs
  induction τs with
  | nil => intro _ _; rfl
  | cons τ τs ih =>
      intro acc hτ
      simp only [List.map_cons, List.foldl_cons]
      rw [hτ τ (by simp)]
      exact ih _ (fun υ hυ => hτ υ (by simp [hυ]))

/-- A layout-preserving lifetime map does not change the symbolic ids. -/
theorem Ty.symbolicIds_mapOptLifetimesNoLayout (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Ty, (τ.mapOptLifetimesNoLayout g).symbolicIds = τ.symbolicIds := by
  intro τ
  induction τ using Ty.induct with
  | lit | var | symbolic | bot => simp only [Ty.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.symbolicIds]
      exact Tys.foldl_symbolicIds_map τs ∅ ih
  | adt T αs τs ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.symbolicIds]
      exact Tys.foldl_symbolicIds_map τs ∅ ih
  | cons T n τs υs _ ihυ =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.symbolicIds]
      exact Tys.foldl_symbolicIds_map υs ∅ ihυ
  | mutBorrow α p c ihp ihc => simp only [Ty.mapOptLifetimesNoLayout, Ty.symbolicIds, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.symbolicIds, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.symbolicIds, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Ty.mapOptLifetimesNoLayout, Ty.symbolicIds, ihp, ihf]
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimesNoLayout, Ty.symbolicIds, ih]
      rw [Tys.foldl_symbolicIds_map τs ∅ ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Ty.mapOptLifetimesNoLayout, Ty.symbolicIds, ih₀, ih₁]
  | variants T τs V _ ihV =>
      rw [Ty.mapOptLifetimesNoLayout_variants, Ty.symbolicIds_variants, Ty.symbolicIds_variants,
        Variants.unionMap_map_optMap]
      exact Variants.unionMap_congr fun υs hm => Tys.foldl_symbolicIds_map υs ∅ (ihV υs hm)

/-- A lifetime map does not change the symbolic ids. -/
theorem Ty.symbolicIds_mapOptLifetimes (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Ty, (τ.mapOptLifetimes g).symbolicIds = τ.symbolicIds := by
  intro τ
  induction τ using Ty.induct with
  | lit | var | symbolic => simp only [Ty.mapOptLifetimes]
  | bot τ _ => simp only [Ty.mapOptLifetimes, Ty.symbolicIds]
  | tuple τs ih =>
      simp only [Ty.mapOptLifetimes, Ty.symbolicIds]
      exact Tys.foldl_symbolicIds_map τs ∅ ih
  | adt T αs τs ih =>
      simp only [Ty.mapOptLifetimes, Ty.symbolicIds]
      exact Tys.foldl_symbolicIds_map τs ∅ ih
  | cons T n τs υs _ ihυ =>
      simp only [Ty.mapOptLifetimes, Ty.symbolicIds]
      exact Tys.foldl_symbolicIds_map υs ∅ ihυ
  | mutBorrow α p c ihp ihc => simp only [Ty.mapOptLifetimes, Ty.symbolicIds, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      simp only [Ty.mapOptLifetimes, Ty.symbolicIds, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimes, Ty.symbolicIds, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Ty.mapOptLifetimes, Ty.symbolicIds, ihp, ihf]
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimes, Ty.symbolicIds, ih]
      rw [Tys.foldl_symbolicIds_map τs ∅ ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Ty.mapOptLifetimes, Ty.symbolicIds, ih₀, ih₁]
  | variants T τs V _ ihV =>
      rw [Ty.mapOptLifetimes_variants, Ty.symbolicIds_variants, Ty.symbolicIds_variants,
        Variants.unionMap_map_optMap]
      exact Variants.unionMap_congr fun υs hm => Tys.foldl_symbolicIds_map υs ∅ (ihV υs hm)

/-- The folded symbolic ids of a list are empty iff those of every element are. -/
theorem Tys.foldl_symbolicIds_eq_empty :
    ∀ (τs : List Ty) (acc : Finset SymbolicId),
      τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) acc = ∅ ↔
        acc = ∅ ∧ ∀ τ ∈ τs, τ.symbolicIds = ∅ := by
  intro τs
  induction τs with
  | nil => intro acc; simp
  | cons τ τs ih =>
      intro acc
      simp only [List.foldl_cons, ih, Finset.union_eq_empty, List.mem_cons, forall_eq_or_imp]
      tauto

/-- Renaming the symbolic ids of a symbol-free type changes nothing. -/
theorem Ty.substSymbolicIds_eq_self_of_symbolicIds {η : SymbolicId → SymbolicId} :
    ∀ τ : Ty, τ.symbolicIds = ∅ → τ.substSymbolicIds η = τ := by
  have hl : ∀ τs : List Ty, (∀ τ ∈ τs, τ.symbolicIds = ∅ → τ.substSymbolicIds η = τ) →
      (∀ τ ∈ τs, τ.symbolicIds = ∅) → τs.map (Ty.substSymbolicIds η) = τs := by
    intro τs ih h
    exact (List.map_congr_left (fun τ hτ => ih τ hτ (h τ hτ))).trans (List.map_id _)
  intro τ
  induction τ using Ty.induct with
  | lit | var => intro _; simp only [Ty.substSymbolicIds]
  | bot τ _ => intro _; simp only [Ty.substSymbolicIds]
  | symbolic s l => intro h; simp [Ty.symbolicIds] at h
  | ifThenElse s τ₀ τ₁ _ _ => intro h; simp [Ty.symbolicIds] at h
  | tuple τs ih =>
      intro h
      simp only [Ty.symbolicIds, Tys.foldl_symbolicIds_eq_empty] at h
      simp only [Ty.substSymbolicIds, hl τs ih h.2]
  | adt T αs τs ih =>
      intro h
      simp only [Ty.symbolicIds, Tys.foldl_symbolicIds_eq_empty] at h
      simp only [Ty.substSymbolicIds, hl τs ih h.2]
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Ty.symbolicIds, Tys.foldl_symbolicIds_eq_empty] at h
      simp only [Ty.substSymbolicIds, hl υs ihυ h.2]
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Ty.symbolicIds, Finset.union_eq_empty] at h
      simp only [Ty.substSymbolicIds, ihp h.1, ihc h.2]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      intro h
      simp only [Ty.symbolicIds] at h
      simp only [Ty.substSymbolicIds, ih h]
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [Ty.symbolicIds, Finset.union_eq_empty] at h
      simp only [Ty.substSymbolicIds, ihp h.1, ihf h.2]
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Ty.symbolicIds, Finset.union_eq_empty] at h
      simp only [Ty.substSymbolicIds, ihp h.1.1, ihc h.1.2, ihf h.2]
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [Ty.symbolicIds, Finset.union_eq_empty, Tys.foldl_symbolicIds_eq_empty] at h
      simp only [Ty.substSymbolicIds, hl τs ihs h.1.2, ih h.2]
  | variants T τs V _ ihV =>
      intro h
      have h' : ∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.symbolicIds = ∅ := by
        intro υs hm υ hυ
        refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
        have := (Ty.mem_symbolicIds_variants (T := T) (τs := τs)).mpr ⟨υs, hm, υ, hυ, hs⟩
        rw [h] at this
        simp at this
      rw [Ty.substSymbolicIds_variants, Variants.map_optMap_id fun υs hm =>
        hl υs (fun υ hυ => ihV υs hm υ hυ) (h' υs hm)]

/-- Shifting does not change the symbolic ids. -/
theorem Ty.symbolicIds_shiftLft (τ : Ty) : ∀ c, (τ.shiftLft c).symbolicIds = τ.symbolicIds := by
  induction τ using Ty.induct with
  | lit | var | symbolic => intro c; simp only [Ty.shiftLft]
  | bot τ _ => intro c; simp only [Ty.shiftLft, Ty.symbolicIds]
  | tuple τs ih =>
      intro c
      simp only [Ty.shiftLft, Ty.symbolicIds]
      exact Tys.foldl_symbolicIds_map τs ∅ (fun τ hτ => ih τ hτ c)
  | adt T αs τs ih =>
      intro c
      simp only [Ty.shiftLft, Ty.symbolicIds]
      exact Tys.foldl_symbolicIds_map τs ∅ (fun τ hτ => ih τ hτ c)
  | cons T n τs υs _ ihυ =>
      intro c
      simp only [Ty.shiftLft, Ty.symbolicIds]
      exact Tys.foldl_symbolicIds_map υs ∅ (fun τ hτ => ihυ τ hτ c)
  | mutBorrow α p q ihp ihq => intro c; simp only [Ty.shiftLft, Ty.symbolicIds, ihp, ihq]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      intro c
      simp only [Ty.shiftLft, Ty.symbolicIds, ih]
  | resLoan α p q β f ihp ihq ihf =>
      intro c
      simp only [Ty.shiftLft, Ty.symbolicIds, ihp, ihq, ihf]
  | resBorrow α p β f ihp ihf => intro c; simp only [Ty.shiftLft, Ty.symbolicIds, ihp, ihf]
  | fnPtr n C τs τ ihs ih =>
      intro c
      simp only [Ty.shiftLft, Ty.symbolicIds, ih]
      rw [Tys.foldl_symbolicIds_map τs ∅ (fun τ hτ => ihs τ hτ (c + 1))]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => intro c; simp only [Ty.shiftLft, Ty.symbolicIds, ih₀, ih₁]
  | variants T τs V _ ihV =>
      intro c
      rw [Ty.shiftLft_variants, Ty.symbolicIds_variants, Ty.symbolicIds_variants,
        Variants.unionMap_map_optMap]
      exact Variants.unionMap_congr fun υs hm =>
        Tys.foldl_symbolicIds_map υs ∅ (fun υ hυ => ihV υs hm υ hυ c)

private theorem Ty.symbolicIds_substDecl_empty_aux {T_d : TypeDecl} (τ : Ty) :
    ∀ (αs : List (Option LftVar)) (τs : List Ty), (∀ τ ∈ τs, τ.symbolicIds = ∅) →
      τ.symbolicIds = ∅ → (τ.substDecl T_d αs τs).symbolicIds = ∅ := by
  have hl : ∀ (αs : List (Option LftVar)) (τs : List Ty) (vs : List Ty),
      (∀ v ∈ vs, v.symbolicIds = ∅ → (v.substDecl T_d αs τs).symbolicIds = ∅) →
      (∀ v ∈ vs, v.symbolicIds = ∅) →
      (vs.map (Ty.substDecl T_d αs τs)).foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅ = ∅ := by
    intro αs τs vs ih h
    rw [Tys.foldl_symbolicIds_eq_empty]
    refine ⟨rfl, fun v hv => ?_⟩
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
    exact ih v₀ hv₀ (h v₀ hv₀)
  induction τ using Ty.induct with
  | lit | symbolic => intro αs τs _ h; simpa only [Ty.substDecl] using h
  | var a =>
      intro αs τs hτs _
      simp only [Ty.substDecl, TypeDecl.tyArg]
      split
      · rename_i j _
        cases hj : τs[j]? with
        | none => simp [Ty.symbolicIds]
        | some τ_j =>
            simp only [Option.getD_some]
            exact hτs τ_j (List.mem_of_getElem? hj)
      · simp [Ty.symbolicIds]
  | bot τ _ => intros; simp only [Ty.substDecl, Ty.symbolicIds]
  | ifThenElse s τ₀ τ₁ _ _ => intro αs τs _ h; simp [Ty.symbolicIds] at h
  | tuple vs ih =>
      intro αs τs hτs h
      simp only [Ty.symbolicIds, Tys.foldl_symbolicIds_eq_empty] at h
      simp only [Ty.substDecl, Ty.symbolicIds]
      exact hl αs τs vs (fun v hv => ih v hv αs τs hτs) h.2
  | adt T βs vs ih =>
      intro αs τs hτs h
      simp only [Ty.symbolicIds, Tys.foldl_symbolicIds_eq_empty] at h
      simp only [Ty.substDecl, Ty.symbolicIds]
      exact hl αs τs vs (fun v hv => ih v hv αs τs hτs) h.2
  | cons T n vs ws _ ihw =>
      intro αs τs hτs h
      simp only [Ty.symbolicIds, Tys.foldl_symbolicIds_eq_empty] at h
      simp only [Ty.substDecl, Ty.symbolicIds]
      exact hl αs τs ws (fun v hv => ihw v hv αs τs hτs) h.2
  | mutBorrow α p c ihp ihc =>
      intro αs τs hτs h
      simp only [Ty.symbolicIds, Finset.union_eq_empty] at h
      simp only [Ty.substDecl, Ty.symbolicIds, ihp αs τs hτs h.1, ihc αs τs hτs h.2,
        Finset.union_empty]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      intro αs τs hτs h
      simp only [Ty.symbolicIds] at h
      simp only [Ty.substDecl, Ty.symbolicIds, ih αs τs hτs h]
  | resBorrow α p β f ihp ihf =>
      intro αs τs hτs h
      simp only [Ty.symbolicIds, Finset.union_eq_empty] at h
      simp only [Ty.substDecl, Ty.symbolicIds, ihp αs τs hτs h.1, ihf αs τs hτs h.2,
        Finset.union_empty]
  | resLoan α p c β f ihp ihc ihf =>
      intro αs τs hτs h
      simp only [Ty.symbolicIds, Finset.union_eq_empty] at h
      simp only [Ty.substDecl, Ty.symbolicIds, ihp αs τs hτs h.1.1, ihc αs τs hτs h.1.2,
        ihf αs τs hτs h.2, Finset.union_empty]
  | fnPtr n C vs τ ihs ih =>
      intro αs τs hτs h
      have hτs' : ∀ τ ∈ τs.map (Ty.shiftLft 0), τ.symbolicIds = ∅ := by
        intro τ' hτ'
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ'
        rw [Ty.symbolicIds_shiftLft]
        exact hτs σ hσ
      simp only [Ty.symbolicIds, Finset.union_eq_empty, Tys.foldl_symbolicIds_eq_empty] at h
      simp only [Ty.substDecl, Ty.symbolicIds, ih _ _ hτs' h.2, Finset.union_empty]
      exact hl _ _ vs (fun v hv => ihs v hv _ _ hτs') h.1.2
  | variants U υs V _ ihV =>
      intro αs τs hτs h
      rw [Ty.substDecl_variants]
      refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
      obtain ⟨ws, hm, w, hw, hs⟩ := Ty.mem_symbolicIds_variants.mp hs
      obtain ⟨ws₀, hm₀, rfl⟩ := Variants.some_mem_map_optMap.mp hm
      obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
      have h₀ : w₀.symbolicIds = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun s' hs' => ?_
        have := (Ty.mem_symbolicIds_variants (T := U) (τs := υs)).mpr ⟨ws₀, hm₀, w₀, hw₀, hs'⟩
        rw [h] at this
        simp at this
      rw [ihV ws₀ hm₀ w₀ hw₀ αs τs hτs h₀] at hs
      simp at hs

/-- Instantiating a symbol-free type with symbol-free arguments is symbol free. -/
theorem Ty.symbolicIds_substDecl_empty {T_d : TypeDecl} {αs : List (Option LftVar)}
    {τs : List Ty} (hτs : ∀ τ ∈ τs, τ.symbolicIds = ∅) (τ : Ty) (h : τ.symbolicIds = ∅) :
    (τ.substDecl T_d αs τs).symbolicIds = ∅ :=
  Ty.symbolicIds_substDecl_empty_aux τ αs τs hτs h


end BorrowCheck.BC

end
