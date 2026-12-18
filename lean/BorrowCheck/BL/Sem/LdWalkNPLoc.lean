module

public import BorrowCheck.BL.Sem.LdSpineGLoc
public import BorrowCheck.BL.Spec.LdWalkOrder

@[expose] public noncomputable section

/-! L4, located: the order side of the segmented walk, on unfoldings. `ResN b w R τ R' τ'`: a code below the input
    unfolding `R` walks (`WalkO`) to one above the output unfolding `R'`. One law per row, at the exact type head. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open ResCore
open Worlds (dead)

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

section Order

variable {w : World} {b : CAtom}

def ResN (b : CAtom) (w : World) (σ τ σ' τ' : Share CAtom K B) : Prop :=
  ∃ σ₀ σ'' : Share CAtom K B, (∀ v, w ≤ v → v ⊩ σ₀ ≤ₕ σ) ∧ WalkO b w σ₀ τ σ'' τ' ∧ (∀ v : World, v ⊩ σ' ≤ₕ σ'') ∧
    σ''.isNone = false

theorem ResN.lower {R₀ R τ R' τ' : Share CAtom K B} (hle : ∀ v, w ≤ v → v ⊩ R₀ ≤ₕ R) (h : ResN b w R₀ τ R' τ') :
    ResN b w R τ R' τ' :=
  let ⟨σ₀, σ'', h0, o, hl, hn⟩ := h; ⟨σ₀, σ'', fun v hv => leHf_trans (h0 v hv) (hle v hv), o, hl, hn⟩

theorem ResN.lendR {s : CAtom} {σ τ σ' τ' : Share CAtom K B} (h : ResN b w σ τ σ' τ') :
    ResN b w σ (.life .show s τ) σ' (.life .show s τ') :=
  let ⟨σ₀, σ'', h0, o, hl, hn⟩ := h; ⟨σ₀, σ'', h0, o.lendR, hl, hn⟩

theorem ResN.loanR {t : CAtom} (ht : dead w t) {σ τ σ' τ' : Share CAtom K B} (h : ResN b w σ τ σ' τ') :
    ResN b w σ (.life .none t τ) σ' (.life .none t τ') :=
  let ⟨σ₀, σ'', h0, o, hl, hn⟩ := h; ⟨σ₀, σ'', h0, o.loanR ht, hl, hn⟩

theorem ResN.pin {y : Nat} {σ τ σ' τ' : Share CAtom K B} (h : ResN b w σ τ σ' τ') :
    ResN b w (.pin y σ) τ (.pin y σ') τ' :=
  let ⟨σ₀, σ'', h0, o, hl, _⟩ := h
  ⟨.pin y σ₀, .pin y σ'', fun v hv => leHf_trans pin_leHf (leHf_trans (h0 v hv) leHf_pin), .pin o,
    fun v => leHf_trans pin_leHf (leHf_trans (hl v) leHf_pin), rfl⟩

theorem ResN.lend {s : CAtom} {σ τ σ' τ' : Share CAtom K B} (h : ResN b w σ τ σ' τ') :
    ResN b w (.life .show s σ) τ (.life .show s σ') τ' :=
  let ⟨_, _, h0, o, hl, _⟩ := h
  ⟨_, _, fun v hv => leHf_show_same (h0 v hv), .lendLive o, fun v => leHf_show_same (hl v), rfl⟩

theorem ResN.wrap {C P κ τ κ' τ' : Share CAtom K B} {e : CAtom} (he : dead w e = true) (hκn : κ.isNone = false)
    (h : ResN b w κ τ κ' τ') : ResN b w (.life (.edit C P) e κ) τ (.life (.edit C P) e κ') τ' :=
  let ⟨σ₀, σ'', h0, o, hl, hn⟩ := h
  ⟨_, _, fun v hv => leHf_edit_of (leHf_refl _ _) (leHf_refl _ _) (h0 v hv) (fun _ _ h => h)
      (fun h => by rw [hκn] at h; cases h),
    .wrap he o,
    fun v => leHf_edit_of (leHf_refl _ _) (leHf_refl _ _) (hl v) (fun _ _ h => h) (fun h => by rw [hn] at h; cases h),
    rfl⟩

theorem resN_base {k kt : Share CAtom K B} {s : CAtom} (hk : k.pinOf = Option.none ∧ k.isNone = false)
    (e : ∀ v : World, dead v s = dead v b) : ResN b w k kt (.life .show s k) (.life .show b kt) :=
  ⟨k, _, fun v _ => leHf_refl v k, .here hk.1 hk.2,
    fun v => leHf_show_parts (leHf_leF (leHf_refl v k)) (leHf_iff.1 (leHf_refl v k)).2 (fun u _ _ => leHf_refl u k)
      fun u _ h => by rw [e u]; exact h, rfl⟩

theorem set_le_selfN {σs : List (Share CAtom K B)} {i : Nat} {x : Share CAtom K B} (hi : i < σs.length) {v : World}
    (h : v ⊩ x ≤ₕ σs[i]) : List.Forall₂ (LeHf v) (σs.set i x) σs := by
  have hx : (σs.set i x)[i]? = some x := by simp [hi]
  have := forall₂_set_refl (R := LeHf v) (fun y => leHf_refl v y) hx h
  rwa [List.set_set, List.set_getElem_self] at this

theorem set_le_setN {σs : List (Share CAtom K B)} {i : Nat} {x y : Share CAtom K B} (hi : i < σs.length) {v : World}
    (h : v ⊩ x ≤ₕ y) : List.Forall₂ (LeHf v) (σs.set i x) (σs.set i y) := by
  have hx : (σs.set i x)[i]? = some x := by simp [hi]
  have := forall₂_set_refl (R := LeHf v) (fun y => leHf_refl v y) hx h
  rwa [List.set_set] at this

theorem resN_tuple {σs τs : List (Share CAtom K B)} {i : Nat} {τ₀ σ' τ₀' : Share CAtom K B} (hi : i < σs.length)
    (hτ : τs[i]? = some τ₀) (h : ResN b w σs[i] τ₀ σ' τ₀') :
    ResN b w (.tuple σs) (.tuple τs) (.tuple (σs.set i σ')) (.tuple (τs.set i τ₀')) := by
  obtain ⟨σ₀, σ'', h0, o, hl, -⟩ := h
  have o' := WalkO.tuple (b := b) (w := w) (σs := σs.set i σ₀) (by simp [hi]) hτ o
  rw [List.set_set] at o'
  exact ⟨_, _, fun v hv => leHf_tuple (set_le_selfN hi (h0 v hv)), o', fun v => leHf_tuple (set_le_setN hi (hl v)), rfl⟩

theorem resN_con {t : B} {n : Nat} {σs τs : List (Share CAtom K B)} {i : Nat} {τ₀ σ' τ₀' : Share CAtom K B}
    (hi : i < σs.length) (hτ : τs[i]? = some τ₀) (h : ResN b w σs[i] τ₀ σ' τ₀') :
    ResN b w (.variant t [(n, σs)]) (.con t n τs) (.variant t [(n, σs.set i σ')]) (.con t n (τs.set i τ₀')) := by
  obtain ⟨σ₀, σ'', h0, o, hl, -⟩ := h
  have o' := WalkO.con (b := b) (w := w) (t := t) (n := n) (σs := σs.set i σ₀) (by simp [hi]) hτ o
  rw [List.set_set] at o'
  exact ⟨_, _, fun v hv => leHf_con (set_le_selfN hi (h0 v hv)), o', fun v => leHf_con (set_le_setN hi (hl v)), rfl⟩

theorem resN_ptr {t : B} {y : Nat} {σ₁ σ₁' τ₀ τ₀' : Share CAtom K B}
    (hτh : Leaf.isRef (K := K) t = true → τ₀.hollow (dead w) = false) (h : ResN b w σ₁ τ₀ σ₁' τ₀') :
    ResN b w (.ptr t (.pin y σ₁)) (.ptr t τ₀) (.ptr t (.pin y σ₁')) (.ptr t τ₀') := by
  obtain ⟨σ₀, σ'', h0, o, hl, -⟩ := h
  exact ⟨_, _, fun v hv => leHf_ptr (leHf_trans pin_leHf (leHf_trans (h0 v hv) leHf_pin)), .ptr hτh (.pin o),
    fun v => leHf_ptr (leHf_trans pin_leHf (leHf_trans (hl v) leHf_pin)), rfl⟩

theorem resN_own {C P κ Cτ Pτ κτ C' Cτ' : Share CAtom K B} {e a' : CAtom} (ha' : dead w a' = false)
    (hκ : κ.hollow (dead w) = true) (hκτ : κτ.hollow (dead w) = true) (hn : κτ.isNone = true → κ.isNone = true)
    (h : ResN b w C Cτ C' Cτ') :
    ResN b w (.life (.edit C P) e κ) (.life (.edit Cτ Pτ) a' κτ) (.life (.edit C' P) e κ)
      (.life (.edit Cτ' Pτ) a' κτ) := by
  obtain ⟨σ₀, σ'', h0, o, hl', -⟩ := h
  exact ⟨_, _, fun v hv => leHf_edit_of (h0 v hv) (leHf_refl _ _) (leHf_refl _ _) (fun _ _ h => h) id,
    .own ha' hκ hκτ hn o, fun v => leHf_edit_of (hl' v) (leHf_refl _ _) (leHf_refl _ _) (fun _ _ h => h) id, rfl⟩

theorem ResN.out {R τ R' R'' τ' : Share CAtom K B} (h : ResN b w R τ R'' τ') (hle : ∀ v : World, v ⊩ R' ≤ₕ R'') :
    ResN b w R τ R' τ' :=
  let ⟨σ₀, σ'', h0, o, hl, hn⟩ := h; ⟨σ₀, σ'', h0, o, fun v => leHf_trans (hle v) (hl v), hn⟩

/-- The base at an unfolding with addresses on top: lent under them, read through them. -/
theorem resN_baseP {kt : Share CAtom K B} {s : CAtom} (e : ∀ v : World, dead v s = dead v b) :
    ∀ k : Share CAtom K B, k.unpin.isNone = false → ResN b w k kt (.life .show s k) (.life .show b kt)
  | .pin y k, h => ((resN_baseP e k (by simpa [Share.unpin] using h)).pin).out
      fun _ => leHf_trans (leHf_show_same pin_leHf) leHf_pin
  | .none _, h => by simp [Share.unpin] at h
  | .val _, _ | .empty _, _ | .tuple _, _ | .variant _ _, _ | .ptr _ _, _ | .life _ _ _, _
  | .nom _ _ _ _, _ | .fn _ _ _, _ | .ex _ _, _ => resN_base ⟨rfl, rfl⟩ e

/-- THE ROOT ORDER: the output unfolding is below the written type wherever the input was below the old one. -/
theorem ResN.lands {R τ R' τ' : Share CAtom K B} (h : ResN b w R τ R' τ') (hF : LeF LeHf w R τ) :
    ∃ σ'' : Share CAtom K B, (∀ v : World, v ⊩ R' ≤ₕ σ'') ∧ ∀ v, w ≤ v → v ⊩ R ≤ₕ τ → v ⊩ σ'' ≤ₕ τ' := by
  obtain ⟨σ₀, σ'', h0, o, hl, -⟩ := h
  exact ⟨σ'', hl, fun v hv hO => o.sound (leFz_trans (fun _ _ _ _ => leHf_trans) (leHf_leF (h0 w le_rfl)) hF) v hv
    (leHf_trans (h0 v hv) hO)⟩

end Order

section Facts

variable {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

variable {w : World} {b : CAtom} {kt : Share CAtom K B}

theorem headG_mono {w : World} : ∀ {σ : Share CAtom K B}, HeadG w true σ → HeadG w false σ
  | .pin _ σ, h => headG_mono (σ := σ) h
  | .life .show _ _, h => ⟨h.1, nofun⟩
  | .life (.edit _ _) _ κ, h => fun hd hn hns => headG_mono (σ := κ) (h hd hn hns)
  | .life .none _ _, h => h
  | .life (.read _) _ _, _ | .val _, _ | .empty _, _ | .tuple _, _ | .variant _ _, _ | .ptr _ _, _
  | .none _, _ | .nom _ _ _ _, _ | .fn _ _ _, _ | .ex _ _, _ => trivial

end Facts

end BorrowCheck.BL.RawI
