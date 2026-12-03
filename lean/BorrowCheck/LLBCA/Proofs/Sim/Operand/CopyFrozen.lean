module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.LftMapTransport
public import BorrowCheck.LLBCA.Proofs.TyVarCtx
public import BorrowCheck.BC.Proofs.Equivariance

/-! # Frozen types and copies

Auxiliary facts for the copy simulation (`Value.sharedCopyFrozen`): the payload of a
type variable is frozen, and so must be its copy. The copy of the payload is taken
towards the concretization of the type variable, which is only known to be
`BC.Ty.AllFrozen` (`TyVarCtx.WellFormed.frozen`) and forgettable in the frozen
context (`TyVarCtx.WellFormed.forget`). Proof-only. -/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime)

/-- **BC copies preserve deep frozenness**: a copy only removes shared loans and
    keeps every other lifetime of the copied type. -/
theorem bcCopy_frozenDeep {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {a b : BC.Ty} (h : BC.Copy D Δ a b) :
    BCValueAllFrozenDeep Γ a → BCValueAllFrozenDeep Γ b := by
  induction h with
  | lit hv hv' =>
      subst hv hv'
      exact id
  | var hv hv' =>
      subst hv hv'
      exact id
  | shrBorrow hv hv' =>
      subst hv hv'
      exact id
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro ha
      simp only [BCValueAllFrozenDeep] at ha ⊢
      intro τ hτ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
      exact ih i (by omega) (ha _ (List.getElem_mem (by omega)))
  | shrLoan hv _ ih =>
      subst hv
      intro ha
      simp only [BCValueAllFrozenDeep] at ha
      exact ih ha.2
  | symbolic hv hv' =>
      subst hv hv'
      exact id
  | ifThenElse hv hv' _ _ ih₀ ih₁ =>
      subst hv hv'
      intro ha
      simp only [BCValueAllFrozenDeep] at ha ⊢
      exact ⟨ih₀ ha.1, ih₁ ha.2⟩
  | fnPtr hv hv' =>
      subst hv hv'
      exact id
  | adt hv hv' =>
      subst hv hv'
      exact id
  | cons hv hv' hlen _ ih =>
      subst hv hv'
      intro ha
      simp only [BCValueAllFrozenDeep] at ha ⊢
      intro υ hυ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hυ
      exact ih i (by omega) (ha _ (List.getElem_mem (by omega)))
  | variants hv hv' _ hnone hlen _ ih =>
      subst hv hv'
      intro ha
      simp only [BCValueAllFrozenDeep] at ha ⊢
      exact BC.Variants.forall_of_pointwise hnone hlen
        (fun n υs υs' h k hk hk' => ih n υs υs' h k hk hk') ha

/-- Opening a binder with lifetimes added as frozen keeps a lifetime frozen or
    bound. -/
private theorem LftFrozenOptOrBound.openLft {Γ : BC.LftCtx} {βs : List Lifetime} {k : Nat}
    {α : Option BC.LftVar} (h : BC.LftFrozenOptOrBound Γ α) :
    BC.LftFrozenOptOrBound (Γ.addFrozen βs) (α.bind (BC.LftVar.open (βs.map some) k)) := by
  rcases α with _ | ⟨a⟩ | ⟨d, i⟩
  · exact h
  · exact Finset.mem_union_left _ h
  · simp only [Option.bind_some, BC.LftVar.open]
    split
    · split
      · rename_i β hβ
        simp only [List.getElem?_map, Option.map_eq_some_iff] at hβ
        obtain ⟨γ, hγ, rfl⟩ := hβ
        rw [BC.LftFrozenOptOrBound_ofOpt]
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_of_getElem? hγ))
      · trivial
    · trivial

/-- **Opening a frozen type** with lifetimes added as frozen gives a frozen type. -/
theorem BC.Ty.AllFrozen.openLft {Γ : BC.LftCtx} {βs : List Lifetime} :
    ∀ (τ : BC.Ty) (k : Nat), τ.AllFrozen Γ →
      (τ.open (βs.map some) k).AllFrozen (Γ.addFrozen βs) := by
  have hsub : Γ.frozen ⊆ (Γ.addFrozen βs).frozen := Finset.subset_union_left
  intro τ
  induction τ using BC.Ty.induct with
  | symbolic s l => intro _ _; simp only [BC.Ty.open, BC.Ty.AllFrozen]
  | lit _ => intro _ _; simp only [BC.Ty.open, BC.Ty.AllFrozen]
  | var _ => intro _ _; simp only [BC.Ty.open, BC.Ty.AllFrozen]
  | bot _ _ => intro _ _; simp only [BC.Ty.open, BC.Ty.AllFrozen]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.AllFrozen] at h ⊢
      exact ⟨ih₀ k h.1, ih₁ k h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.AllFrozen] at h ⊢
      exact ⟨LftFrozenOptOrBound.openLft h.1, LftFrozenOptOrBound.openLft h.2.1,
        ihp k h.2.2.1, ihc k h.2.2.2.1, ihf k h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.AllFrozen] at h ⊢
      exact ⟨LftFrozenOptOrBound.openLft h.1, LftFrozenOptOrBound.openLft h.2.1,
        ihp k h.2.2.1, ihf k h.2.2.2⟩
  | tuple τs ih =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.AllFrozen, List.forall_mem_map] at h ⊢
      exact fun τ' hτ' => ih τ' hτ' k (h τ' hτ')
  | mutBorrow α p c ihp ihc =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.AllFrozen] at h ⊢
      exact ⟨LftFrozenOptOrBound.openLft h.1, ihp k h.2.1, ihc k h.2.2⟩
  | shrBorrow α τ ih =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.AllFrozen] at h ⊢
      exact ⟨LftFrozenOptOrBound.openLft h.1, ih k h.2⟩
  | mutLoan α τ ih =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.AllFrozen] at h ⊢
      exact ⟨LftFrozenOptOrBound.openLft h.1, ih k h.2⟩
  | shrLoan α τ ih =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.AllFrozen] at h ⊢
      exact ⟨LftFrozenOptOrBound.openLft h.1, ih k h.2⟩
  | box τ ih =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.AllFrozen] at h ⊢
      exact ih k h
  | adt T αs τs ih =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.AllFrozen, List.forall_mem_map] at h ⊢
      exact ⟨fun α hα => LftFrozenOptOrBound.openLft (h.1 α hα),
        fun τ' hτ' => ih τ' hτ' k (h.2 τ' hτ')⟩
  | cons T n τs υs ihτ ihυ =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.AllFrozen, List.forall_mem_map] at h ⊢
      exact fun υ hυ => ihυ υ hυ k (h υ hυ)
  | variants T τs V ihτ ihV =>
      intro k h
      simp only [BC.Ty.open_variants, BC.Ty.AllFrozen] at h ⊢
      exact BC.Variants.forall_map_optMap_of (fun υs hυs υ hυ hf => ihV υs hυs υ hυ k hf) h
  | fnPtr n C τs τ ihs ih =>
      intro k h
      simp only [BC.Ty.open, BC.Ty.AllFrozen, List.forall_mem_map] at h ⊢
      obtain ⟨hC, hτs, hτ⟩ := h
      refine ⟨fun α hα => ?_, fun τ' hτ' => ihs τ' hτ' (k + 1) (hτs τ' hτ'), ih (k + 1) hτ⟩
      rcases BC.LftVarConstraint.lifetimes_openLft hα with hα | hα
      · exact hsub (hC α hα)
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hα)

/-- A closed lifetime frozen or bound is frozen. -/
private theorem frozenOpt_of_orBound {Γ : BC.LftCtx} {α : Option BC.LftVar}
    (hc : BC.LftVar.ClosedIn [] α) (h : BC.LftFrozenOptOrBound Γ α) :
    BC.LftFrozenOpt Γ (BC.LftVar.toFree? α) := by
  rcases α with _ | ⟨a⟩ | ⟨d, i⟩
  · exact h
  · exact h
  · simp [BC.LftVar.ClosedIn] at hc

/-- **A closed frozen type is deep frozen**: `BCValueAllFrozenDeep` opens the
    binder of a function pointer with fresh lifetimes, frozen in the extended
    context, where `BC.Ty.AllFrozen` accepts the bound lifetimes as they are.
    Converse of the private `BCValueAllFrozenDeep.allFrozen` of the copy
    simulation (`Operand.lean`). -/
theorem BC.Ty.AllFrozen.toDeep :
    ∀ (τ : BC.Ty) {Γ : BC.LftCtx}, τ.Closed → τ.AllFrozen Γ → BCValueAllFrozenDeep Γ τ := by
  have hcomp : ∀ {A : List Nat} {τs : List BC.Ty}, BC.Tys.ClosedIn A τs →
      ∀ τ ∈ τs, τ.ClosedIn A := fun h => BC.Tys.LC_iff.mp h
  refine BC.Ty.induct_open (motive := fun τ => ∀ {Γ : BC.LftCtx},
      τ.Closed → τ.AllFrozen Γ → BCValueAllFrozenDeep Γ τ) ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow
    ?shrLoan ?resBorrow ?resLoan ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
    ?variants
  case lit => intros; simp only [BCValueAllFrozenDeep]
  case var => intros; simp only [BCValueAllFrozenDeep]
  case bot => intros; simp only [BCValueAllFrozenDeep]
  case symbolic => intros; simp only [BCValueAllFrozenDeep]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ hc h
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.AllFrozen] at h
    simp only [BCValueAllFrozenDeep]
    exact ⟨ih₀ hc.1 h.1, ih₁ hc.2 h.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf Γ hc h
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.AllFrozen] at h
    simp only [BCValueAllFrozenDeep]
    exact ⟨frozenOpt_of_orBound hc.1 h.1, frozenOpt_of_orBound hc.2.2.2.1 h.2.1,
      ihp hc.2.1 h.2.2.1, ihc hc.2.2.1 h.2.2.2.1, ihf hc.2.2.2.2 h.2.2.2.2⟩
  case resBorrow =>
    intro α p β f ihp ihf Γ hc h
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.AllFrozen] at h
    simp only [BCValueAllFrozenDeep]
    exact ⟨frozenOpt_of_orBound hc.1 h.1, frozenOpt_of_orBound hc.2.2.1 h.2.1,
      ihp hc.2.1 h.2.2.1, ihf hc.2.2.2 h.2.2.2⟩
  case tuple =>
    intro τs ih Γ hc h
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.AllFrozen] at h
    simp only [BCValueAllFrozenDeep]
    exact fun τ' hτ' => ih τ' hτ' (hcomp hc τ' hτ') (h τ' hτ')
  case mutBorrow =>
    intro α p c ihp ihc Γ hc h
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.AllFrozen] at h
    simp only [BCValueAllFrozenDeep]
    exact ⟨frozenOpt_of_orBound hc.1 h.1, ihp hc.2.1 h.2.1, ihc hc.2.2 h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ hc h
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.AllFrozen] at h
    simp only [BCValueAllFrozenDeep]
    exact ⟨frozenOpt_of_orBound hc.1 h.1, ih hc.2 h.2⟩
  case mutLoan =>
    intro α τ ih Γ hc h
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.AllFrozen] at h
    simp only [BCValueAllFrozenDeep]
    exact ⟨frozenOpt_of_orBound hc.1 h.1, ih hc.2 h.2⟩
  case shrLoan =>
    intro α τ ih Γ hc h
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.AllFrozen] at h
    simp only [BCValueAllFrozenDeep]
    exact ⟨frozenOpt_of_orBound hc.1 h.1, ih hc.2 h.2⟩
  case box =>
    intro τ ih Γ hc h
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.AllFrozen] at h
    simp only [BCValueAllFrozenDeep]
    exact ih hc h
  case adt =>
    intro T αs τs ih Γ hc h
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.AllFrozen] at h
    simp only [BCValueAllFrozenDeep]
    exact ⟨fun α hα => frozenOpt_of_orBound (hc.1 α hα) (h.1 α hα),
      fun τ' hτ' => ih τ' hτ' (hcomp hc.2 τ' hτ') (h.2 τ' hτ')⟩
  case cons =>
    intro T n τs υs _ ihυ Γ hc h
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.AllFrozen] at h
    simp only [BCValueAllFrozenDeep]
    exact fun υ hυ => ihυ υ hυ (hcomp hc.2 υ hυ) (h υ hυ)
  case variants =>
    intro T τs V _ ihV Γ hc h
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Variants.LC_iff] at hc
    simp only [BC.Ty.AllFrozen] at h
    simp only [BCValueAllFrozenDeep]
    exact fun υs hυs υ hυ => ihV υs hυs υ hυ (hc.2 υs hυs υ hυ) (h υs hυs υ hυ)
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ hc h
    simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hc
    simp only [BC.Ty.AllFrozen] at h
    obtain ⟨hcC, hcτs, hcτ⟩ := hc
    obtain ⟨hC, hτs, hτ⟩ := h
    obtain ⟨βs, hfr⟩ := BC.Fresh.exists (Γ.lifetimes ∪ (BC.Ty.fnPtr n C τs τ).lifetimes) n
    have hlen : βs.length = n := hfr.1
    have hsub : Γ.frozen ⊆ (Γ.addFrozen βs).frozen := Finset.subset_union_left
    simp only [BCValueAllFrozenDeep]
    refine ⟨βs, _, hfr, (BC.LftVarConstraint.map_toFree_toVar_of_closed
        (BC.LftVarConstraint.closed_openBody_of_closedIn hlen hcC)).symm,
      fun α hα => ?_, fun τ' hτ' => ?_, ?_⟩
    · rcases BC.LftVarConstraint.lifetimes_openLft hα with hα | hα
      · exact hsub (hC α hα)
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hα)
    · exact (ihop 0 (βs.map some)).1 τ' hτ'
        (BC.Ty.closed_openBody hlen (hcomp hcτs τ' hτ'))
        (BC.Ty.AllFrozen.openLft τ' 0 (hτs τ' hτ'))
    · exact (ihop 0 (βs.map some)).2 (BC.Ty.closed_openBody hlen hcτ)
        (BC.Ty.AllFrozen.openLft τ 0 hτ)

/-- Keeping the frozen lifetimes maps the frozen context into the full one. -/
private theorem keepFrozen_morphism_self (Γ : BC.LftCtx) :
    FrozenForget.LftMorphism (FrozenForget.keepFrozen Γ) Γ.frozenOnly Γ := by
  have hdead : ∀ {α}, BC.LftDead Γ.frozenOnly α →
      BC.LftDead Γ (FrozenForget.keepFrozen Γ α) := by
    intro α hd
    cases hd with
    | @dead a hmem₀ ha =>
        subst hmem₀
        change _ ∉ Γ.frozen at ha
        change BC.LftDead _ (if a ∈ Γ.frozen then some a else none)
        rw [if_neg ha]
        exact (.emptyDead rfl)
    | emptyDead hempty₀ =>
        subst hempty₀
        exact (.emptyDead rfl)
  have horder : ∀ {α β}, BC.LftLe Γ.frozenOnly α β →
      BC.LftLe Γ (FrozenForget.keepFrozen Γ α) (FrozenForget.keepFrozen Γ β) := by
    intro α β hαβ
    induction hαβ with
    | refl heq =>
        exact .reflOld (congrArg _ heq)
    | @assum a b hc =>
        have hc := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
        change BC.LftLe _ (if a ∈ Γ.frozen then some a else none)
          (if b ∈ Γ.frozen then some b else none)
        rw [if_pos hc.1, if_pos hc.2.1]
        exact hc.2.2
    | trans _ _ ihab ihbc =>
        exact .trans ihab ihbc
    | deadLe hd =>
        exact .deadLe (hdead hd)
  exact ⟨rfl, horder, hdead⟩

/-- **Forgettability without type variables holds under any `Δ`.** The
    derivation is instantiated through a declaration binding the live lifetimes
    of `Γ` and the lifetimes of `τ` to themselves, and no type variable. -/
theorem BC.Forgettable.ofEmptyTyVars {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {inside : Bool} {τ : BC.Ty}
    (hw : τ.WellFormed D BC.TyVarCtx.empty)
    (h : BC.Forgettable D BC.TyVarCtx.empty Γ ∅ inside τ) :
    BC.Forgettable D Δ Γ ∅ inside τ := by
  let F := Γ.live ∪ τ.fullLifetimes
  let αs : List (Option Lifetime) := F.toList.map (fun β => some (id β))
  have harg : ∀ {a : Lifetime}, a ∈ F → (BC.lftDecl F).lftArg αs a = some a :=
    fun ha => BC.lftDecl_lftArg (σ := id) ha
  have hdead : ∀ {α : Option Lifetime}, BC.LftDead Γ α →
      BC.LftDead Γ (α.bind ((BC.lftDecl F).lftArg αs)) := by
    intro α hα
    cases hα with
    | emptyDead hempty₀ =>
        subst hempty₀
        exact (.emptyDead rfl)
    | @dead a hmem₀ hn =>
        subst hmem₀
        show BC.LftDead Γ ((BC.lftDecl F).lftArg αs a)
        by_cases haF : a ∈ F
        · rw [harg haF]
          exact .dead rfl hn
        · rw [BC.lftDecl_lftArg_none haF]
          exact (.emptyDead rfl)
  have hlft : BC.LftSubstOk (BC.lftDecl F) αs Γ Γ := by
    refine ⟨?_, hdead⟩
    intro α β hl
    induction hl with
    | refl he => exact .reflOld (congrArg (·.bind ((BC.lftDecl F).lftArg αs)) he)
    | @assum a b hcon =>
        show BC.LftLe Γ ((BC.lftDecl F).lftArg αs a) ((BC.lftDecl F).lftArg αs b)
        rw [harg (Finset.mem_union_left _ (Γ.liveValid ⟨a, b⟩ hcon).1),
          harg (Finset.mem_union_left _ (Γ.liveValid ⟨a, b⟩ hcon).2)]
        exact .assum hcon
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd => exact .deadLe (hdead hd)
  have hok : BC.SubstOk D Δ BC.TyVarCtx.empty (BC.lftDecl F) αs [] Γ Γ :=
    ⟨hlft, fun a hfa => by simp [BC.TyVarForget, BC.TyVarCtx.empty] at hfa,
      by simp [BC.lftDecl], fun v hv => by simp at hv,
      fun a ha => by simp [BC.TyVarCtx.empty] at ha⟩
  have hs := BC.Forgettable.substDeclCS (T_d := BC.lftDecl F) (αs := αs) (ρs := []) hD h Γ hok hw
  have hself : τ.substDecl (BC.lftDecl F) (αs.map BC.LftVar.ofOpt) [] = τ :=
    BC.Ty.substDecl_eq_self (BC.LftVar.map_map_ofOpt_shift 0 αs)
      (fun _ => BC.lftDecl_tyArg) τ (fun x hx => by
        rw [← BC.TypeDecl.lftArg_map (f := BC.LftVar.ofOpt) rfl,
          harg (Finset.mem_union_right _ hx)]
        rfl)
  rwa [Finset.image_empty, hself] at hs

/-- **The forget constraint of a type variable in the ambient context.**
    `TyVarCtx.WellFormed.forget` states the forgettability of a concretization
    in the frozen context `Γ.frozenOnly` and without type variables; since the
    concretization is frozen, it is forgettable in `Γ` under any `Δ`. -/
theorem forget_of_frozenOnly {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {τ : BC.Ty} {inside : Bool}
    (hw : τ.WellFormed D BC.TyVarCtx.empty) (hfrozen : τ.AllFrozen Γ)
    (h : BC.Forgettable D BC.TyVarCtx.empty Γ.frozenOnly ∅ inside τ) :
    BC.Forgettable D Δ Γ ∅ inside τ := by
  have hm : FrozenForget.LftMorphism (FrozenForget.killOptFree Γ.frozenOnly) Γ.frozenOnly Γ := by
    rw [FrozenForget.frozenOnly_killOptFree]
    exact keepFrozen_morphism_self Γ
  have hv := FrozenForget.allFrozen_allValid τ hfrozen
  have hw' : (τ.killOutside Γ.frozenOnly).WellFormed D BC.TyVarCtx.empty := by
    rw [BC.Ty.killOutside_eq_of_valid hv]
    exact hw
  have hf' := FrozenForget.forgettable_morphism hD h _ hm hw hw'
    (BC.KillRel.killOutside Γ.frozenOnly τ)
  rw [Finset.image_empty, BC.Ty.killOutside_eq_of_valid hv] at hf'
  exact BC.Forgettable.ofEmptyTyVars hD hw hf'

end BorrowCheck.LLBCA

end
