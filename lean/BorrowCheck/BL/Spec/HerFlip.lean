module

public import BorrowCheck.BL.Spec.DueK
public import BorrowCheck.BL.Spec.Cut
public import BorrowCheck.BL.Spec.HerSoundEnd
public import BorrowCheck.BL.Spec.HerInvert
public import BorrowCheck.BL.Spec.NomUnfold
public import BorrowCheck.BL.Spec.InvertLeEv

@[expose] public section

/-! What the flip of the real codes to the owner's order `LeHf` asks: settlement on the atoms `N`, and the
    order's facts the located layer reads. -/

namespace BorrowCheck.BL

universe u x w

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead)

def Share.SettlesOnKH (v : W) (N : A → Bool) (σ : Share A K B) : Prop :=
  ∀ o, σ.DueK N o → LeHf v o.1 o.2

variable {v : W} {N N' : A → Bool} {σ ρ : Share A K B}

theorem Share.SettlesOnKH.mono (hN : ∀ a, N a → N' a) (h : σ.SettlesOnKH v N') : σ.SettlesOnKH v N :=
  fun o ho => h o (ho.mono hN)

theorem settlesOnKH_of_settlesH (hN : ∀ a, N a → dead v a) (h : σ.SettlesH v) : σ.SettlesOnKH v N :=
  fun o ho => Share.settlesH_iff.1 h o (Share.dues_mono hN ho.toDue)

theorem settlesOnKH_supp [DecidableEq A] (h : ∀ a, N a → σ.dues (fun x => decide (x = a)) = ∅) :
    σ.SettlesOnKH v N := fun o ho => by
  obtain ⟨a, ha, h'⟩ := Share.due_atom (d := N) (σ := σ) ho.toDue
  rw [h a ha] at h'; exact h'.elim

theorem unpin_leHf {w : W} : ∀ σ : Share A K B, w ⊩ σ.unpin ≤ₕ σ
  | .pin _ σ => leHf_trans (unpin_leHf σ) leHf_pin
  | .val _ | .empty _ | .tuple _ | .variant _ _ | .ptr _ _ | .none _ | .life _ _ _ | .nom _ _ _ _ | .fn _ _ _ =>
    leHf_refl _ _

theorem res_ref_leHf {w : W} {a b : A} {P T : Share A K B} {L : Layout B}
    (hab : ∀ v, w ≤ v → dead v b → dead v a) :
    w ⊩ .life (.edit (.life .none a P) T) b (.none L) ≤ₕ .life .none a (.life (.edit P T) b (.none L)) := by
  refine leHf_loan_iff.2 ⟨by simp, fun v _ ha => leHf_edit_of ((loan_leHf_dead ha).2 (leHf_refl v P))
    (leHf_refl v T) (leHf_refl v _) (fun _ _ h => h) id, fun v hv π k C P' hm => .inr ?_⟩
  change Share.DueP _ _ _ at hm
  generalize e : (π, k, (C, P')) = x at hm
  cases hm with
  | cont h => cases h
  | here h =>
    cases e
    exact ⟨P, T, Share.DueP.here h, (loan_leHf_dead (hab v hv h)).2 (leHf_refl v P), leHf_refl v T⟩
  | hereTop _ h => cases h
  | content h =>
    cases e
    cases h with
    | cont h' => exact ⟨C, P', Share.DueP.content h', leHf_refl v C, leHf_refl v P'⟩

theorem whnf_leHf_ptr {w : W} {b : B} {σ τ : Share A K B} (h : w ⊩ σ ≤ₕ .ptr b τ)
    (hn : τ.silent (dead w) = false) (hw : σ.Whnf (dead w)) :
    σ.Void ∨ ∃ σ', σ = .ptr b σ' ∧ (τ.pinOf = Option.none ∨ σ'.pinOf = τ.pinOf) ∧ w ⊩ σ' ≤ₕ τ := by
  rcases whnf_le_ptr (leHf_le h) hn hw with hv | ⟨σ', rfl, hp, -⟩
  · exact .inl hv
  · obtain ⟨-, -, h'⟩ := leHf_ptr_inv h
    exact .inr ⟨σ', rfl, hp, h'.resolve_right fun ⟨_, hs, _⟩ => Bool.false_ne_true (hn.symm.trans hs)⟩

theorem whnf_leHf_ptr_box {w : W} {b : B} {σ τ : Share A K B} (hk : Leaf.isRef (K := K) b = false)
    (h : w ⊩ σ ≤ₕ .ptr b τ) (hw : σ.Whnf (dead w)) :
    σ.Void ∨ ∃ σ', σ = .ptr b σ' ∧ (τ.pinOf = Option.none ∨ σ'.pinOf = τ.pinOf) ∧ w ⊩ σ' ≤ₕ τ := by
  rcases whnf_le_ptr_box hk (leHf_le h) hw with hv | ⟨σ', rfl, hp, -⟩
  · exact .inl hv
  · obtain ⟨-, -, h'⟩ := leHf_ptr_inv h
    exact .inr ⟨σ', rfl, hp, h'.resolve_right fun ⟨hr, _⟩ => by simp [hk] at hr⟩

theorem whnf_leHf_owner {w : W} {σ C P σ₀ : Share A K B} {a : A} (h : w ⊩ σ ≤ₕ .life (.edit C P) a σ₀)
    (ha : dead w a = false) (hw : σ.Whnf (dead w)) :
    σ.Void ∨ ∃ C' P' a' σ₁, σ = .life (.edit C' P') a' σ₁ ∧ dead w a' = false ∧ w ⊩ C' ≤ₕ C ∧
      w ⊩ P ≤ₕ P' ∧ w ⊩ σ₁ ≤ₕ σ₀ ∧ ∀ u, w ≤ u → dead u a' → dead u a := by
  rcases whnf_le_owner (leHf_le h) ha hw with hv | ⟨C', P', a', σ₁, rfl, ha', -⟩
  · exact .inl hv
  by_cases hs : σ₁.silent (dead w) = true
  · obtain ⟨h1, h2, h3, h4⟩ := leHf_edit_inv ha' hs ha h
    exact .inr ⟨C', P', a', σ₁, rfl, ha', h1, h2, h3, h4⟩
  · have e : (Share.life (.edit C' P') a' σ₁).hd (dead w) = .absurd σ₁.layout := by
      rw [Share.hd_alive ha']; simp [Access.head, hs]
    exact .inl (Share.void_of_absurd (by simpa [Share.Surface] using ha') hw.2 e)

namespace Share

variable {w : W} {σs : List (Share A K B)} {t : B} {a : A}

theorem DroppableH.complete (h : σ.DroppableH w) : σ.complete (dead w) := (droppableH_iff.1 h w le_rfl).1

theorem droppableH_tuple : (tuple σs).DroppableH w ↔ ∀ σ ∈ σs, σ.DroppableH w := by
  simp only [droppableH_iff, settlesH_tuple, complete_tuple]
  exact ⟨fun h σ hσ v hv => ⟨(h v hv).1 σ hσ, (h v hv).2 σ hσ⟩,
    fun h v hv => ⟨fun σ hσ => (h σ hσ v hv).1, fun σ hσ => (h σ hσ v hv).2⟩⟩

theorem droppableH_variant {alts : List (Nat × List (Share A K B))} :
    (variant t alts).DroppableH w ↔ ∀ a ∈ alts, ∀ σ ∈ a.2, σ.DroppableH w := by
  simp only [droppableH_iff, settlesH_variant, complete_variant]
  exact ⟨fun h a ha σ hσ v hv => ⟨(h v hv).1 a ha σ hσ, (h v hv).2 a ha σ hσ⟩,
    fun h v hv => ⟨fun a ha σ hσ => (h a ha σ hσ v hv).1, fun a ha σ hσ => (h a ha σ hσ v hv).2⟩⟩

theorem droppableH_ptr : (ptr t σ).DroppableH w ↔ σ.FundedH w := by
  simp [droppableH_iff, FundedH]

theorem droppableH_pin {x : Nat} : (pin x σ).DroppableH w ↔ σ.DroppableH w := by
  simp only [droppableH_iff, settlesH_pin, complete_pin]

theorem DroppableH.dead_of_loan {P : Share A K B} (h : (life .none a P).DroppableH w) : dead w a := by
  by_contra ha
  exact h.complete (.live (fun _ _ h => by cases h) (Bool.eq_false_iff.2 ha))

theorem not_droppableH_none {L : Layout B} : ¬ (none L : Share A K B).DroppableH w := fun h => h.complete .none

theorem not_droppableH_edit_none {C P : Share A K B} {L : Layout B} :
    ¬ (life (.edit C P) a (.none L)).DroppableH w := fun h => by
  cases hd : dead w a
  · exact h.complete (.liveEdit hd rfl)
  · exact h.complete (.dead hd .none)

theorem not_droppableH_read_none {U : Share A K B} {L : Layout B} :
    ¬ (life (.read U) a (.none L)).DroppableH w := fun h => by
  cases hd : dead w a
  · exact h.complete (.live (fun _ _ e => by cases e) hd)
  · exact h.complete (.dead hd .none)

end Share

section Adt

open BorrowCheck.BC (Shape)
open BorrowCheck.BC FromBC

variable [Adts] {ι : Interp A} {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
  (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)} {τs : List Ty} (hlen : τs.length = T_d.typeVars.length)
  {W' : Type} [Worlds W' A] {w : W'}
include hD hd hlen

theorem shareIn_adt_leHf_inst :
    w ⊩ shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) ≤ₕ .variant (.adt T (τs.map ι.shapeOf)) (instAlts ι T_d αs τs) := by
  have := nom_leHf_unfold (w := w) (t := Shape.adt T (τs.map ι.shapeOf)) (kc := .args (ι.argSks τs))
    (ats := ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (σs := τs.map (shareIn ι))
  rwa [unfold_shareIn_adt hd, declAlts_eq hD hd hlen, ← shareIn_adt'] at this

end Adt

end BorrowCheck.BL
