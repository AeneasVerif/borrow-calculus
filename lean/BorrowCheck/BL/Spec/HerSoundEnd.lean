module

public import BorrowCheck.BL.Spec.HerSound
public import BorrowCheck.BL.Spec.SoundEndAdt
public import BorrowCheck.BL.Spec.SoundEndLft
public import BorrowCheck.BL.Spec.SoundSub
public import BorrowCheck.BL.Spec.PayCg
public import BorrowCheck.BL.Spec.PayGuard

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

/-! Endable at the owner's order `LeHf` (`hereditary-order-on-paper.md` §4.4). -/

namespace BorrowCheck.BL

section Equations
variable {W : Type*} {A : Type} {K B : Type*} [Worlds W A] [Leaf K B] [LeafLe W K] {v : W}
  {σ C P : Share A K B} {σs : List (Share A K B)} {π : Access A K B} {a : A} {b : B} {L : Layout B} {oo : Bool}

open Worlds (dead)

def Access.SettlesH (v : W) (a : A) (own : Bool) (π : Access A K B) : Prop :=
  ∀ o ∈ π.dues (dead v) (dead v a) own, LeHf v o.1 o.2

namespace Share
theorem settlesH_iff : σ.SettlesH v ↔ ∀ o ∈ σ.dues (dead v), LeHf v o.1 o.2 :=
  ⟨fun h _ ho => let ⟨_, _, hm⟩ := Share.Due.posn ho; h _ _ _ _ hm, fun h _ _ _ _ hm => h _ hm.due⟩

@[simp] theorem settlesH_val {k : K} : (val k : Share A K B).SettlesH v ↔ True := by simp [settlesH_iff]
@[simp] theorem settlesH_empty : (empty L : Share A K B).SettlesH v ↔ True := by simp [settlesH_iff]
@[simp] theorem settlesH_none : (none L : Share A K B).SettlesH v ↔ True := by simp [settlesH_iff]
@[simp] theorem settlesH_fn {n : FnNode K} {as : List A} : (fn n as b : Share A K B).SettlesH v ↔ True := by
  simp [settlesH_iff]
@[simp] theorem settlesH_tuple : (tuple σs).SettlesH v ↔ ∀ σ ∈ σs, σ.SettlesH v := by
  simp only [settlesH_iff, mem_dues_tuple, forall_exists_index, and_imp]
  exact ⟨fun h σ hσ o ho => h o σ hσ ho, fun h o σ hσ ho => h σ hσ o ho⟩
@[simp] theorem settlesH_variant {alts : List (Nat × List (Share A K B))} :
    (variant b alts).SettlesH v ↔ ∀ a ∈ alts, ∀ σ ∈ a.2, σ.SettlesH v := by
  simp only [settlesH_iff, mem_dues_variant, forall_exists_index, and_imp]
  exact ⟨fun h a ha σ hσ o ho => h o a ha σ hσ ho, fun h o a ha σ hσ ho => h a ha σ hσ o ho⟩
@[simp] theorem settlesH_ptr : (ptr b σ).SettlesH v ↔ σ.SettlesH v := by simp [settlesH_iff]
@[simp] theorem settlesH_life : (life π a σ).SettlesH v ↔ π.SettlesH v a (!σ.isNone) ∧ σ.SettlesH v := by
  simp only [settlesH_iff, Access.SettlesH, mem_dues_life, or_imp, forall_and]
@[simp] theorem settlesH_pin {x : Nat} : (pin x σ).SettlesH v ↔ σ.SettlesH v := by simp [settlesH_iff]
end Share

namespace Access
@[simp] theorem settlesH_none : (none : Access A K B).SettlesH v a oo ↔ True := by simp [Access.SettlesH]
@[simp] theorem settlesH_show : («show» : Access A K B).SettlesH v a oo ↔ True := by simp [Access.SettlesH]
@[simp] theorem settlesH_read : (read C).SettlesH v a oo ↔ True := by simp [Access.SettlesH]
@[simp] theorem settlesH_edit :
    (edit C P).SettlesH v a oo ↔ C.SettlesH v ∧ (dead v a → LeHf v C P) ∧
      (dead v a → oo = true → LeHf v C (.none C.layout)) := by
  simp only [Access.SettlesH, Share.settlesH_iff, mem_dues_edit, or_imp, forall_and]
  cases dead v a <;> cases oo <;> simp [and_comm, and_assoc]
end Access

end Equations

namespace Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts]

section Settle
variable {W A : Type} [Worlds W A] {D : DeclCtx}

/-- `Gd` over any order `X` at its base: every due of the base in `X`. -/
inductive GdX (D : DeclCtx) (X : Rel W A BCLeaf Shape) (w : W) : Sh A → Prop
  | base {σ : Sh A} : (∀ o ∈ σ.dues (dead w), X w o.1 o.2) → GdX D X w σ
  | tuple {σs : List (Sh A)} : (∀ σ ∈ σs, GdX D X w σ) → GdX D X w (.tuple σs)
  | variant {b : Shape} {alts : List (Nat × List (Sh A))} : (∀ a ∈ alts, ∀ σ ∈ a.2, GdX D X w σ) →
      GdX D X w (.variant b alts)
  | ptr {b : Shape} {σ : Sh A} : GdX D X w σ → GdX D X w (.ptr b σ)
  | life {π : Access A BCLeaf Shape} {a : A} {σ : Sh A} : (∀ C P, π = .edit C P → dead w a = false) →
      (∀ C P, π = .edit C P → GdX D X w C) → GdX D X w σ → GdX D X w (.life π a σ)
  | nom {kc} {U : String} {U_d : TypeDecl} {ss : List Shape} {a₀ : A} {as : List A} {σs : List (Sh A)} :
      D.HasTypeDecl U U_d → declCodeLen kc.argSks ≤ as.length →
      U_d.lifetimes.length ≤ (declLfts kc.argSks as).length → (∀ x ∈ declLfts kc.argSks as, dead w x = false) →
      (∀ j (hj : j < σs.length), OwnedVar D U_d j → GdX D X w σs[j]) → GdX D X w (.nom (.adt U ss) kc (a₀ :: as) σs)

variable {X : Rel W A BCLeaf Shape}

theorem gdX_shareR {w : W} {lft : Option Lifetime → A} {shp : String → Shape} {ty : String → Sh A}
    {ck : String → Ty} {ca : String → List A} {sym : SymbolicId → Literal.Ty → Literal.Val} {p : Variance}
    {T_d : TypeDecl} {υ : Ty} (hck : ∀ a, (ca a).length = (ck a).slots.length) (h : WfVariance D p T_d υ) (hN : υ.noEmptyLifetime) (hL : ∀ β ∈ υ.lifetimes, dead w (lft (some β)) = false)
    (ht : ∀ k b, Rch D k υ (.var b) → GdX D X w (ty b)) : GdX D X w (shareR lft shp ck ca ty sym υ) := by
  induction h with
  | lit hv => subst hv; exact .base fun o ho => by simp [shareR] at ho
  | var _ hv => subst hv; exact ht 0 _ .refl
  | tuple hv _ ih =>
    subst hv
    simp only [Ty.noEmptyLifetime] at hN
    simp only [shareR, shareRs_eq]
    refine .tuple fun σ hσ => ?_
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact ih i hi (hN _ hτ) (fun β hβ => hL β (by simp only [Ty.lifetimes]; exact mem_foldl_lifetimes hτ hβ))
      (fun k b r => ht k b (.tuple hτ r))
  | @mutBorrow p T_d v α τ_p τ_c hv _ _ _ _ ihc =>
    subst hv
    simp only [Ty.noEmptyLifetime] at hN
    simp only [shareR, toFree?_do]
    refine .ptr (.life (fun C P e => ?_) (fun C P e => ?_) (.base fun o ho => by simp at ho)) <;> cases e
    · exact gd_none (fun h => hN.1 (by subst h; rfl)) fun β e => hL β (by subst e; simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?])
    · exact ihc hN.2.2 (fun β hβ => hL β (by simp [Ty.lifetimes, hβ])) (fun k b r => ht k b (.mutBorrow r))
  | shrBorrow hv =>
    subst hv
    simp only [shareR]
    exact .ptr (.life (fun C P e => by cases e) (fun C P e => by cases e) (.base fun o ho => by simp at ho))
  | @resBorrow p T_d v α β τ_p τ_f hv _ _ _ _ ihp _ =>
    subst hv
    simp only [Ty.noEmptyLifetime] at hN
    simp only [shareR, toFree?_do]
    refine .ptr (.life (fun C P e => by cases e) (fun C P e => by cases e)
      (.life (fun C P e => ?_) (fun C P e => ?_) (.base fun o ho => by simp at ho))) <;> cases e
    · exact gd_none (fun h => hN.2.1 (by subst h; rfl)) fun γ e => hL γ (by subst e; simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?])
    · exact ihp hN.2.2.1 (fun γ hγ => hL γ (by simp [Ty.lifetimes, hγ])) (fun k b r => ht k b (.resBorrow r))
  | @mutLoan p T_d v α τ hv _ _ ih =>
    subst hv
    simp only [Ty.noEmptyLifetime] at hN
    simp only [shareR]
    exact .life (fun C P e => by cases e) (fun C P e => by cases e)
      (ih hN.2 (fun β hβ => hL β (by simp [Ty.lifetimes, hβ])) (fun k b r => ht k b (.mutLoan r)))
  | @shrLoan p T_d v α τ hv _ _ ih =>
    subst hv
    simp only [Ty.noEmptyLifetime] at hN
    simp only [shareR]
    exact .life (fun C P e => by cases e) (fun C P e => by cases e)
      (ih hN.2 (fun β hβ => hL β (by simp [Ty.lifetimes, hβ])) (fun k b r => ht k b (.shrLoan r)))
  | @resLoan p T_d v α β τ_p τ_c τ_f hv _ _ _ _ _ _ ihc ihf =>
    subst hv
    simp only [Ty.noEmptyLifetime] at hN
    simp only [shareR, toFree?_do]
    split
    · refine .life (fun C P e => ?_) (fun C P e => ?_) (.life (fun C P e => by cases e) (fun C P e => by cases e) ?_)
      · cases e
        exact gd_none (fun h => hN.1 (by subst h; rfl)) fun γ e => hL γ (by subst e; simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?])
      · cases e
        exact ihc hN.2.2.2.1 (fun γ hγ => hL γ (by simp [Ty.lifetimes, hγ])) (fun k b r => ht k b (.resLoanC r))
      · exact ihf hN.2.2.2.2 (fun γ hγ => hL γ (by simp [Ty.lifetimes, hγ])) (fun k b r => ht k b (.resLoanF r))
    · exact .base fun o ho => absurd ho (Share.not_mem_dues_absurdOf _ _)
  | @box p T_d v τ hv _ ih =>
    subst hv
    simp only [Ty.noEmptyLifetime] at hN
    simp only [shareR]
    exact .ptr (ih hN (fun β hβ => hL β (by simp [Ty.lifetimes, hβ])) (fun k b r => ht k b (.box r)))
  | @adt p T_d v Υ U_d αs τs hv hd hlenα hlenτ _ _ ih =>
    subst hv
    simp only [Ty.noEmptyLifetime] at hN
    simp only [shareR, shareRs_eq, List.map_map, Function.comp_def, LftVar.toFree?_ofOpt]
    obtain ⟨hdl, hle⟩ := declLfts_app (codeAtoms_len hck sym lft τs)
    refine .nom hd hle (by simp only [BCLeaf.argSks, List.append_eq, hdl]; simp [hlenα]) (fun x hx => ?_) (fun j hj ho => ?_)
    · simp only [BCLeaf.argSks, List.append_eq, hdl] at hx
      obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hx
      refine gd_none (fun h => hN.1 _ (List.mem_map_of_mem hα) (by subst h; rfl)) fun β e => hL β ?_
      subst e
      simp only [Ty.lifetimes]
      refine Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hα, ?_⟩))
      simp [LftVar.toFree?]
    · have hj' : j < τs.length := by simpa using hj
      obtain ⟨hjU, n, k₁, υ', hυ', r₁⟩ := ho
      simp only [List.getElem_map]
      have hL' : ∀ β ∈ τs[j].lifetimes, dead w (lft (some β)) = false := fun β hβ => hL β (by
        simp only [Ty.lifetimes]
        exact Finset.mem_union_right _ (mem_foldl_lifetimes (List.getElem_mem hj') hβ))
      exact ih j hj' (hN.2 _ (List.getElem_mem hj')) hL' (fun k b r => ht _ b (.adt hd hυ' hjU r₁ hj' r))
  | cons hv _ ih =>
    subst hv
    simp only [Ty.noEmptyLifetime] at hN
    simp only [shareR, shareRs_eq, Share.con]
    refine .variant fun a ha σ hσ => ?_
    rw [List.mem_singleton] at ha
    subst ha
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact ih i hi (hN.2 _ hτ) (fun β hβ => hL β (by simp only [Ty.lifetimes]; exact mem_foldl_lifetimes hτ hβ))
      (fun k b r => ht _ b (.cons hτ r))
  | fnPtr hv => subst hv; exact .base fun o ho => (Share.mem_dues_fn.1 ho).elim
  | bot hv => subst hv; exact .base fun o ho => by simp [shareR] at ho

theorem gdX_fields [AdtsDecls D] (hD : D.WellFormed) {w : W} {U : String} {U_d : TypeDecl} {ss : List Shape}
    {sks : List Ty} {a₀ : A} {as : List A} {σs : List (Sh A)} (hU : D.HasTypeDecl U U_d)
    (hle : declCodeLen sks ≤ as.length) (hlen : U_d.lifetimes.length ≤ (declLfts sks as).length)
    (hal : ∀ x ∈ declLfts sks as, dead w x = false) (hargs : ∀ j (hj : j < σs.length), OwnedVar D U_d j → GdX D X w σs[j])
    {a : Nat × List (Sh A)} (ha : a ∈ declAlts U_d ss sks a₀ as σs) {σ : Sh A} (hσ : σ ∈ a.2) : GdX D X w σ := by
  unfold declAlts at ha
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 ha
  have hn' : n < U_d.constructors.length := by simpa using hn
  have hc : U_d.constructors[n] = U_d.ctor n := by simp [TypeDecl.ctor, List.getElem?_eq_getElem hn']
  simp only [List.getElem_mapIdx, hc, List.mem_map] at hσ
  obtain ⟨υ, hυ, rfl⟩ := hσ
  have hmem : U_d.ctor n ∈ U_d.constructors := hc ▸ List.getElem_mem hn'
  have hcons := (hD.consistent hU).1 _ hmem υ hυ
  refine gdX_shareR (declCa_slots hle) (hD.ctor_wfVariance hU n hυ) (hD.ctor_noEmptyLifetime hU n hυ) (fun β hβ => ?_) (fun k b r => ?_)
  · have hb : β ∈ U_d.lifetimes.map LftBinder.name := by
      simpa [TypeDecl.boundLifetimes] using hcons.1 hβ
    obtain ⟨i, hi⟩ : ∃ i, U_d.lftIdx β = some i := by
      cases e : U_d.lftIdx β with
      | some i => exact ⟨i, rfl⟩
      | none => exact absurd (List.findIdx?_eq_none_iff.1 e β hb) (by simp)
    obtain ⟨hi', -⟩ := lftIdx_spec hi
    simp only [declLft, hi]
    rw [getD_lt _ (by simp only [declLfts] at hlen; omega)]
    exact hal _ (List.getElem_mem _)
  · simp only [declTy]
    split
    · rename_i j hj
      have hjl := tyIdx_lt hj
      obtain ⟨hlt, hjn', -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
      have hjn : U_d.typeVars[j].name = b := by simpa using hjn'
      by_cases hjσ : j < σs.length
      · rw [getD_lt _ hjσ]
        exact hargs j hjσ ⟨hjl, n, k, υ, hυ, hjn ▸ r⟩
      · rw [getD_ge _ (not_lt.1 hjσ)]
        exact .base fun o ho => by simp at ho
    · exact .base fun o ho => by simp at ho

theorem GdX.settles [AdtsDecls D] (hD : D.WellFormed) {w : W} {σ : Sh A} (h : GdX D X w σ) :
    ∀ o ∈ σ.dues (dead w), X w o.1 o.2 := by
  intro o ho
  change σ.Due (dead w) o at ho
  induction ho with
  | tuple hm hd ih =>
    cases h with
    | base hs => exact hs _ (.tuple hm hd)
    | tuple hall => exact ih (hall _ hm)
  | variant ha hσ hd ih =>
    cases h with
    | base hs => exact hs _ (.variant ha hσ hd)
    | variant hall => exact ih (hall _ ha _ hσ)
  | ptr hd ih =>
    cases h with
    | base hs => exact hs _ (.ptr hd)
    | ptr g => exact ih g
  | pin hd _ =>
    cases h with
    | base hs => exact hs _ (.pin hd)
  | cont hd ih =>
    cases h with
    | base hs => exact hs _ (.cont hd)
    | life _ _ g => exact ih g
  | here hda =>
    cases h with
    | base hs => exact hs _ (.here hda)
    | life hπ _ _ => exact absurd hda (by simp [hπ _ _ rfl])
  | hereTop hda hnσ =>
    cases h with
    | base hs => exact hs _ (.hereTop hda hnσ)
    | life hπ _ _ => exact absurd hda (by simp [hπ _ _ rfl])
  | content hd ih =>
    cases h with
    | base hs => exact hs _ (.content hd)
    | life _ hπ _ => exact ih (hπ _ _ rfl)
  | nom ha hσ hd ih =>
    cases h with
    | base hs => exact hs _ (.nom ha hσ hd)
    | nom hU hle hlen hal hargs =>
      rw [unfold_adt hU] at ha
      exact ih (gdX_fields hD hU hle hlen hal hargs ha hσ)

/-- The guarded development at the owner's order `LeHf`. -/
abbrev GdH (D : DeclCtx) (w : W) : Sh A → Prop := GdX D LeHf w

theorem GdH.settlesH [AdtsDecls D] (hD : D.WellFormed) {w : W} {σ : Sh A} (h : GdH D w σ) : σ.SettlesH w :=
  Share.settlesH_iff.2 (h.settles hD)

end Settle

section Meanings
variable (W A : Type) [Worlds W A]

/-- The type arguments settle in the owner's order `LeHf`. -/
def ArgsAliveHf (T : TyArgs A) (w : W) : Prop := ∀ a, (T.ty a).SettlesH w

/-- The meaning of `Ty.Endable` at `LeHf`. -/
def EndableSemHf (Δ : TyVarCtx) (Γ : LftCtx) (τ : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), ForgetsHf Δ ι.args w → CodesOk ι w → ArgsAliveHf W A ι.args w → Models ι.lft Γ w →
    (∀ α, dead w (ι.lft α) → LftDead Γ α) → (shareIn ι τ).SettlesH w

end Meanings

variable {W A : Type} [Worlds W A] {D : DeclCtx} {Δ : TyVarCtx}

section Endable

theorem endableHf_lit {Γ : LftCtx} {l : Literal.Ty} : EndableSemHf W A Δ Γ (.lit l) :=
  fun _ _ _ _ _ _ _ => by simp

theorem endableHf_var {Γ : LftCtx} {a : String} : EndableSemHf W A Δ Γ (.var a) :=
  fun _ _ _ _ hal _ _ => by rw [shareIn_var]; exact hal a

theorem endableHf_tuple {Γ : LftCtx} {τs : List Ty} (ih : ∀ i (hi : i < τs.length), EndableSemHf W A Δ Γ τs[i]) :
    EndableSemHf W A Δ Γ (.tuple τs) := by
  intro ι w ha hco hal hm hx
  simp only [shareIn_tuple, settlesH_tuple, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  intro τ hτ
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
  exact ih i hi ι w ha hco hal hm hx

theorem endableHf_mutBorrow {Γ : LftCtx} {α : Option Lifetime} {τ_p τ_c : Ty}
    (hs : LftDead Γ α → SubOrdHf W A Δ Γ ∅ .regular τ_c τ_p) (ih : EndableSemHf W A Δ Γ τ_c) :
    EndableSemHf W A Δ Γ (.mutBorrow α τ_p τ_c) := by
  intro ι w ha hco hal hm hx
  simp only [shareIn_mutBorrow, toFree?_do, settlesH_ptr, settlesH_life, Access.settlesH_edit, settlesH_none,
    Share.isNone_none, Bool.not_true, Bool.false_eq_true, false_implies, implies_true, and_true]
  exact ⟨ih ι w ha hco hal hm hx, fun hd => ((hs (hx _ hd) ι w ha hco hm).2 (by decide)).2.2 w le_rfl (by simp)⟩

theorem endableHf_shrBorrow {Γ : LftCtx} {α : Option Lifetime} {τ : Ty} : EndableSemHf W A Δ Γ (.shrBorrow α τ) :=
  fun _ _ _ _ _ _ _ => by rw [shareIn_shrBorrow']; simp

theorem endableHf_resBorrow {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ_f : Ty} (ih : EndableSemHf W A Δ Γ τ_p)
    (hs : LftDead Γ β → SubOrdHf W A Δ Γ ∅ .regular τ_p τ_f) : EndableSemHf W A Δ Γ (.resBorrow α τ_p β τ_f) := by
  intro ι w ha hco hal hm hx
  simp only [shareIn_resBorrow, toFree?_do, settlesH_ptr, settlesH_life, Access.settlesH_none,
    Access.settlesH_edit, settlesH_none, Share.isNone_none, Bool.not_true, Bool.false_eq_true, false_implies,
    implies_true, true_and, and_true]
  exact ⟨ih ι w ha hco hal hm hx, fun hd => ((hs (hx _ hd) ι w ha hco hm).2 (by decide)).2.2 w le_rfl (by simp)⟩

theorem endableHf_mutLoan {Γ : LftCtx} {α : Option Lifetime} {τ : Ty} (ih : EndableSemHf W A Δ Γ τ) :
    EndableSemHf W A Δ Γ (.mutLoan α τ) := fun ι w ha hco hal hm hx => by
  simpa using ih ι w ha hco hal hm hx

theorem endableHf_shrLoan {Γ : LftCtx} {α : Option Lifetime} {τ : Ty} (ih : EndableSemHf W A Δ Γ τ) :
    EndableSemHf W A Δ Γ (.shrLoan α τ) := fun ι w ha hco hal hm hx => by
  rw [shareIn_shrLoan']; simpa using ih ι w ha hco hal hm hx

theorem endableHf_resLoan {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty} (ihc : EndableSemHf W A Δ Γ τ_c)
    (ihf : EndableSemHf W A Δ Γ τ_f)
    (hs : LftDead Γ α → SubOrdHf W A Δ Γ ∅ .regular (.mutBorrow α τ_p τ_c) (.bot (.mutBorrow α τ_p τ_c))) :
    EndableSemHf W A Δ Γ (.resLoan α τ_p τ_c β τ_f) := by
  intro ι w ha hco hal hm hx
  by_cases he : τ_c.shape = τ_f.shape
  · rw [shareIn_resLoan he]
    simp only [toFree?_do, settlesH_life, Access.settlesH_edit, Access.settlesH_none, Share.isNone_life,
      Bool.not_false, forall_const, true_and]
    have H : ∀ hd : dead w (ι.lft α), ∀ v, w ≤ v → (shareIn ι (.mutBorrow α τ_p τ_c)).SettlesH v :=
      fun hd v hv => settle_antitoneH (((hs (hx _ hd) ι w ha hco hm).2 (by decide)).2.2 w le_rfl (by simp)) hv
        (by simp)
    simp only [shareIn_mutBorrow, toFree?_do, settlesH_ptr, settlesH_life, Access.settlesH_edit,
      settlesH_none, Share.isNone_none, Bool.not_true, Bool.false_eq_true, false_implies, implies_true, and_true] at H
    exact ⟨⟨ihc ι w ha hco hal hm hx, fun hd => (H hd w le_rfl).2 hd,
      fun hd => leHf_none_iff.2 ⟨rfl, fun v hv => (H hd v hv).1⟩⟩, ihf ι w ha hco hal hm hx⟩
  · rw [shareIn_resLoan_ne he]
    exact Share.settlesH_iff.2 fun _ ho => absurd ho (Share.not_mem_dues_absurdOf _ _)

theorem endableHf_box {Γ : LftCtx} {τ : Ty} (ih : EndableSemHf W A Δ Γ τ) : EndableSemHf W A Δ Γ (.box τ) :=
  fun ι w ha hco hal hm hx => by simpa using ih ι w ha hco hal hm hx

theorem endableHf_bot {Γ : LftCtx} {τ : Ty} : EndableSemHf W A Δ Γ (.bot τ) := fun _ _ _ _ _ _ _ => by simp

theorem endableHf_fnPtr {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty} :
    EndableSemHf W A Δ Γ (.fnPtr n C τs τ) := fun _ _ _ _ _ _ _ => by rw [shareIn_fnPtr']; simp

theorem endableHf_adtPending {Γ : LftCtx} {T : String} {αs : List (Option Lifetime)} {τs : List Ty}
    (hF : ForgSemHf W A Δ Γ ∅ false (.adt T (αs.map LftVar.ofOpt) τs)) :
    EndableSemHf W A Δ Γ (.adt T (αs.map LftVar.ofOpt) τs) :=
  fun ι w ha hco _ hm _ => (hF ι w ha hco hm).1 w le_rfl

theorem endableHf_adt [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Ty} (hd : D.HasTypeDecl T T_d) (hlα : T_d.lifetimes.length ≤ αs.length)
    (hnp : ¬ AdtLftPending Γ αs) (hs : ∀ j (hj : j < τs.length), T_d.varIsForget j = true → EndableSemHf W A Δ Γ τs[j]) :
    EndableSemHf W A Δ Γ (.adt T (αs.map LftVar.ofOpt) τs) := by
  intro ι w ha hco hal hm hx
  rw [shareIn_adt', List.cons_append]
  obtain ⟨hdl, hle⟩ := declLfts_app (l := αs.map ι.lft) (argAtoms_length ι τs)
  refine GdH.settlesH hD (GdX.nom (kc := BCLeaf.args (ι.argSks τs)) (as := αs.map ι.lft ++ ι.argAtoms τs) hd hle
    (by simp only [BCLeaf.argSks, List.append_eq, hdl]; simpa using hlα) (fun x hx' => ?_)
    (fun j hj ho => ?_))
  · simp only [BCLeaf.argSks, List.append_eq, hdl] at hx'
    obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hx'
    by_contra hd'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hα
    exact hnp ⟨i, hi, hx _ (by simpa using hd')⟩
  · have hj' : j < τs.length := by simpa using hj
    simp only [List.getElem_map]
    exact .base (Share.settlesH_iff.1 (hs j hj' (ho.forget hD hd) ι w ha hco hal hm hx))

theorem endableHf_cons {Γ : LftCtx} {T : String} {n : Nat} {τs υs : List Ty}
    (ih : ∀ k (hk : k < υs.length), EndableSemHf W A Δ Γ υs[k]) : EndableSemHf W A Δ Γ (.cons T n τs υs) := by
  intro ι w ha hco hal hm hx
  simp only [shareIn_cons, Share.con, settlesH_variant, List.mem_singleton, forall_eq, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  intro τ hτ
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
  exact ih i hi ι w ha hco hal hm hx

theorem endableHf_variants {Γ : LftCtx} {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    (ih : ∀ m υs, Variants.lookup V m = some υs → ∀ k (hk : k < υs.length), EndableSemHf W A Δ Γ υs[k]) :
    EndableSemHf W A Δ Γ (.variants T τs V) := by
  intro ι w ha hco hal hm hx
  rw [shareIn_variants, settlesH_variant]
  intro a ha' σ hσ
  obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp ha'
  change a.2 = υs.map (shareIn ι) at heq
  rw [heq] at hσ
  obtain ⟨υ, hυ, rfl⟩ := List.mem_map.1 hσ
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
  exact ih a.1 υs hlu k hk ι w ha hco hal hm hx

theorem endableHf_symbolic {Γ : LftCtx} {s : SymbolicId} {l : Literal.Ty} : EndableSemHf W A Δ Γ (.symbolic s l) :=
  fun _ _ _ _ _ _ _ => by rw [shareIn_symbolic]; unfold symLeaf; split <;> simp

theorem endableHf_ifThenElse {Γ : LftCtx} {s : SymbolicId} {τ₀ τ₁ : Ty} (ih₀ : EndableSemHf W A Δ Γ τ₀)
    (ih₁ : EndableSemHf W A Δ Γ τ₁) : EndableSemHf W A Δ Γ (.ifThenElse s τ₀ τ₁) := by
  intro ι w ha hco hal hm hx
  rw [shareIn_ifThenElse]
  split
  · split
    · exact ih₀ ι w ha hco hal hm hx
    · exact ih₁ ι w ha hco hal hm hx
  · simp

theorem endable_soundHf [Kill W A] [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {τ : Ty}
    (h : Ty.Endable D Δ Γ τ) (hw : τ.WellFormed D Δ) : EndableSemHf W A Δ Γ τ := by
  induction h with
  | lit e => subst e; exact endableHf_lit
  | var e => subst e; exact endableHf_var
  | tuple e _ ih =>
    subst e
    exact endableHf_tuple fun i hi => ih i hi (Ty.WellFormed.tuple_iff.1 hw _ (List.getElem_mem hi))
  | mutBorrow e hs _ ih =>
    subst e
    have h' := Ty.WellFormed.mutBorrow_iff.1 hw
    exact endableHf_mutBorrow (fun hd => subtype_soundHf hD (hs hd) h'.2.2.1) (ih h'.2.2.1)
  | shrBorrow e => subst e; exact endableHf_shrBorrow
  | resBorrow e _ hs ih =>
    subst e
    have h' := Ty.WellFormed.resBorrow_iff.1 hw
    exact endableHf_resBorrow (ih h'.2.1) fun hd => subtype_soundHf hD (hs hd) h'.2.1
  | mutLoan e _ ih => subst e; exact endableHf_mutLoan (ih (Ty.WellFormed.mutLoan_iff.1 hw).1)
  | shrLoan e _ ih => subst e; exact endableHf_shrLoan (ih (Ty.WellFormed.shrLoan_iff.1 hw).1)
  | resLoan e _ _ hs ihc ihf =>
    subst e
    have h' := Ty.WellFormed.resLoan_iff.1 hw
    exact endableHf_resLoan (ihc h'.2.2.2.1) (ihf h'.2.2.2.2.1) fun hd => subtype_soundHf hD (hs hd)
      (Ty.WellFormed.mutBorrow_iff.2 ⟨h'.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.2.1⟩)
  | box e _ ih => subst e; exact endableHf_box (ih (Ty.WellFormed.box_iff.1 hw))
  | bot e => subst e; exact endableHf_bot
  | fnPtr e => subst e; exact endableHf_fnPtr
  | adtPending e hd hp hF => subst e; exact endableHf_adtPending (forgettable_soundHf hD hF hw)
  | adt e hd hp _ ih =>
    subst e
    have h' := (Ty.Formed.adt_iff ..).1 hw.formed
    exact endableHf_adt hD hd (le_of_eq (by simpa using (h'.1 _ hd).1)) hp
      fun j hj hfg => ih j hj hfg ((Ty.WellFormed.adt_iff.1 hw).2.1 _ (List.getElem_mem hj))
  | cons e _ ih =>
    subst e
    exact endableHf_cons fun k hk => ih k hk ((Ty.WellFormed.cons_iff.1 hw).2.2 _ (List.getElem_mem hk))
  | symbolic e => subst e; exact endableHf_symbolic
  | ifThenElse e _ _ ih₀ ih₁ =>
    subst e
    have h' := Ty.WellFormed.ifThenElse_iff.1 hw
    exact endableHf_ifThenElse (ih₀ h'.2.1) (ih₁ h'.2.2)
  | @variants _ _ _ V e _ ih =>
    subst e
    have hwV : ∀ m υs, Variants.lookup V m = some υs → ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := by
      cases hw with | variants hv _ _ _ _ _ _ _ h => cases hv; exact h | _ => cases ‹_›
    exact endableHf_variants fun m υs hlu k hk => ih m υs hlu k hk (hwV m υs hlu k hk)

end Endable

end Sound

end BorrowCheck.BL
