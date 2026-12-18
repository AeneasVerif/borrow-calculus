module

public import BorrowCheck.BL.Spec.InterpCall
public import BorrowCheck.BL.Spec.SoundEndAdt
public import BorrowCheck.BL.Spec.HerSoundEnd
public import BorrowCheck.BL.Spec.HerBudgetLaws

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! `ArgsSettle` at the owner's order `LeHf`. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts] {W A : Type} [Worlds W A] {D : DeclCtx} {ι : Interp A} {w : W}

theorem gdH_shareIn_live {Δ : TyVarCtx} {Γ : LftCtx} {τ : Ty} (hw : τ.WellFormed D Δ)
    (hP : ∀ α ∈ Γ.live, dead w (ι.lft (some α)) = false) (hargs : ∀ a, (ι.args.ty a).SettlesLiveH w) :
    τ.LiveLifetimes Γ → GdH D w (shareIn ι τ) := by
  induction hw with
  | lit h => intro _; subst h; exact .base fun _ _ _ _ hm _ => by cases hm
  | var h _ => intro _; subst h; rw [shareIn_var]; exact .base (hargs _)
  | symbolic h =>
    intro _; subst h; rw [shareIn_symbolic]
    exact .base (by
      unfold symLeaf; split
      · exact fun _ _ _ _ hm _ => by cases hm
      · exact fun _ _ _ _ hm _ => by cases hm with | variant ha => cases ha)
  | tuple h _ ih =>
    intro hl; subst h
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at hl
    rw [shareIn_tuple]
    refine .tuple fun σ hσ => ?_
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact ih _ hτ (hl _ hτ)
  | @adt v T αs τs T_d h hd hlα hlτ _ ih =>
    intro hl; subst h
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at hl
    rw [shareIn_adt', List.cons_append]
    obtain ⟨hdl, hle⟩ := declLfts_app (l := αs.map ι.lft) (argAtoms_length ι τs)
    refine .nom hd hle (by simp only [BCLeaf.argSks, List.append_eq, hdl]; simp [hlα]) (fun x hx => ?_) (fun j hj _ => ?_)
    · simp only [BCLeaf.argSks, List.append_eq, hdl] at hx
      obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hx
      have h1 := hl.1 _ (List.mem_map_of_mem (f := LftVar.ofOpt) hα)
      rcases α with _ | a
      · exact (h1 : LftLiveOpt Γ none).elim
      · exact hP a h1
    · have hj' : j < τs.length := by simpa using hj
      simp only [List.getElem_map]
      exact ih _ (List.getElem_mem hj') (hl.2 _ (List.getElem_mem hj'))
  | cons h _ _ _ _ _ _ _ _ ih =>
    intro hl; subst h
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at hl
    rw [shareIn_cons]
    refine .variant fun a ha σ hσ => ?_
    simp only [List.mem_singleton] at ha
    subst ha
    obtain ⟨υ, hυ, rfl⟩ := List.mem_map.1 hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hυ
    exact ih _ hυ (hl _ hυ)
  | box h _ ih =>
    intro hl; subst h
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at hl
    exact .ptr (ih hl)
  | mutBorrow h _ _ _ _ ihc =>
    intro hl; subst h
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at hl
    refine .ptr (.life (fun C P e => ?_) (fun C P e => ?_) (.base fun _ _ _ _ hm _ => by cases hm)) <;> cases e
    · exact over_atom (P := fun x => dead w x = false) hP _ hl.1
    · exact ihc hl.2.2
  | shrBorrow h _ _ =>
    intro hl; subst h
    exact .ptr (.life (fun C P e => by cases e) (fun C P e => by cases e) (.base fun _ _ _ _ hm _ => by cases hm))
  | resBorrow h _ _ _ ihp _ =>
    intro hl; subst h
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at hl
    refine .ptr (.life (fun C P e => by cases e) (fun C P e => by cases e)
      (.life (fun C P e => ?_) (fun C P e => ?_) (.base fun _ _ _ _ hm _ => by cases hm))) <;> cases e
    · exact over_atom (P := fun x => dead w x = false) hP _ hl.2.2.1
    · exact ihp hl.2.1
  | mutLoan h _ ih =>
    intro hl; subst h
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at hl
    exact .life (fun C P e => by cases e) (fun C P e => by cases e) (ih hl.2)
  | shrLoan h _ ih =>
    intro hl; subst h
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at hl
    exact .life (fun C P e => by cases e) (fun C P e => by cases e) (ih hl.2)
  | @resLoan _ _ _ _ τ_c τ_f h _ _ _ _ _ _ ihc ihf =>
    intro hl; subst h
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at hl
    by_cases hcf : τ_c.shape = τ_f.shape
    · rw [shareIn_resLoan hcf]
      refine .life (fun C P e => ?_) (fun C P e => ?_)
        (.life (fun C P e => by cases e) (fun C P e => by cases e) (ihf hl.2.2.2.2)) <;> cases e
      · exact over_atom (P := fun x => dead w x = false) hP _ hl.1
      · exact ihc hl.2.2.1
    · rw [shareIn_resLoan_ne hcf]; exact .base (Share.droppableH_iff.1 (droppableH_absurdOf _) w le_rfl).2.settlesLiveH
  | bot h => intro _; subst h; exact .base fun _ _ _ _ hm _ => by cases hm
  | ifThenElse h _ _ _ ih₀ ih₁ =>
    intro hl; subst h
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at hl
    rw [shareIn_ifThenElse]
    split
    · split
      · exact ih₀ hl.1
      · exact ih₁ hl.2
    · exact .base fun _ _ _ _ hm _ => by cases hm
  | fnPtr h => intro _; subst h; exact .base fun _ _ _ _ hm _ => by cases hm
  | @variants _ _ _ V _ _ h _ _ _ _ _ _ _ _ _ ih =>
    intro hl; subst h
    simp only [Ty.LiveLifetimes, Ty.allLifetimes] at hl
    rw [shareIn_variants]
    refine .variant fun a ha σ hσ => ?_
    obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp ha
    rw [heq] at hσ
    obtain ⟨υ, hυ, rfl⟩ := List.mem_map.1 hσ
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
    exact ih a.1 υs hlu k hk (hl υs (Variants.lookup_mem hlu) _ hυ)

theorem settlesLiveH_shareIn_live [AdtsDecls D] (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx} {τ : Ty}
    (hw : τ.WellFormed D Δ) (hP : ∀ α ∈ Γ.live, dead w (ι.lft (some α)) = false)
    (hargs : ∀ a, (ι.args.ty a).SettlesLiveH w) (hl : τ.LiveLifetimes Γ) : (shareIn ι τ).SettlesLiveH w :=
  (gdH_shareIn_live hw hP hargs hl).settlesLiveH hD

end BorrowCheck.BL.Sound
