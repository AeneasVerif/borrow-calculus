module

public import BorrowCheck.BL.Spec.Props

@[expose] public section

namespace BorrowCheck.BL

universe u x w

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A]

open Worlds (dead)

inductive PStep | tup (i : Nat) | alt (n j : Nat) | ptr | content | ex (alive : Bool)
  deriving DecidableEq

/-- Every existential packing crossed along `π` has all its witness atoms alive. -/
def PStep.ExAlive : List PStep → Prop
  | [] => True
  | .ex b :: π => b = true ∧ PStep.ExAlive π
  | _ :: π => PStep.ExAlive π

@[simp] theorem PStep.exAlive_nil : PStep.ExAlive [] := trivial
@[simp] theorem PStep.exAlive_tup {i : Nat} {π : List PStep} : PStep.ExAlive (.tup i :: π) ↔ PStep.ExAlive π := Iff.rfl
@[simp] theorem PStep.exAlive_alt {n j : Nat} {π : List PStep} : PStep.ExAlive (.alt n j :: π) ↔ PStep.ExAlive π := Iff.rfl
@[simp] theorem PStep.exAlive_ptr {π : List PStep} : PStep.ExAlive (.ptr :: π) ↔ PStep.ExAlive π := Iff.rfl
@[simp] theorem PStep.exAlive_content {π : List PStep} : PStep.ExAlive (.content :: π) ↔ PStep.ExAlive π := Iff.rfl
@[simp] theorem PStep.exAlive_ex {b : Bool} {π : List PStep} : PStep.ExAlive (.ex b :: π) ↔ b = true ∧ PStep.ExAlive π := Iff.rfl

inductive DKind | here | top
  deriving DecidableEq

section DuesP
variable [Leaf K B]

/-- The dues of a share, each with its position and kind. -/
inductive Share.DueP (d : A → Bool) : Share A K B → List PStep × DKind × (Share A K B × Share A K B) → Prop
  | tuple {σs : List (Share A K B)} {i : Nat} {σ π k o} : σs[i]? = some σ → DueP d σ (π, k, o) →
      DueP d (.tuple σs) (.tup i :: π, k, o)
  | variant {b : B} {alts : List (Nat × List (Share A K B))} {n : Nat} {σs : List (Share A K B)} {j : Nat}
      {σ π k o} : (n, σs) ∈ alts → σs[j]? = some σ → DueP d σ (π, k, o) →
      DueP d (.variant b alts) (.alt n j :: π, k, o)
  | ptr {b : B} {σ π k o} : DueP d σ (π, k, o) → DueP d (.ptr b σ) (.ptr :: π, k, o)
  | pin {y : Nat} {σ x} : DueP d σ x → DueP d (.pin y σ) x
  | cont {acc : Access A K B} {a : A} {σ x} : DueP d σ x → DueP d (.life acc a σ) x
  | here {C P : Share A K B} {a : A} {σ} : d a → DueP d (.life (.edit C P) a σ) ([], .here, (C, P))
  | hereTop {C P : Share A K B} {a : A} {σ} : d a → σ.isNone = false →
      DueP d (.life (.edit C P) a σ) ([], .top, (C, .none C.layout))
  | content {C P : Share A K B} {a : A} {σ π k o} : DueP d C (π, k, o) →
      DueP d (.life (.edit C P) a σ) (.content :: π, k, o)
  | ex {as : List A} {σ π k o} : DueP d σ (π, k, o) →
      DueP d (.ex as σ) (.ex (as.all fun a => !d a) :: π, k, o)
  | nom0 {b : B} {kc : K} {as : List A} {ts : List (Share A K B)} {alt : NomAlt A K B} {j : Nat}
      {σ π k o} : alt ∈ Leaf.unfoldEx b kc as ts → (h0 : alt.exCount = 0) →
      (alt.inst0 h0)[j]? = some σ → DueP d σ (π, k, o) →
      DueP d (.nom b kc as ts) (.alt alt.tag j :: π, k, o)
  | nomEx {b : B} {kc : K} {as : List A} {ts : List (Share A K B)} {alt : NomAlt A K B}
      {γs : Fin alt.exCount → A} {j : Nat} {σ π k o} :
      alt ∈ Leaf.unfoldEx b kc as ts → 0 < alt.exCount →
      (alt.inst γs)[j]? = some σ → DueP d σ (π, k, o) →
      DueP d (.nom b kc as ts) (.ex ((List.ofFn γs).all fun a => !d a) :: .alt alt.tag j :: π, k, o)

def Share.duesP (d : A → Bool) (σ : Share A K B) : Set (List PStep × DKind × (Share A K B × Share A K B)) :=
  {x | σ.DueP d x}

variable {d : A → Bool} {σ : Share A K B} {o : Share A K B × Share A K B}

theorem Share.DueP.due {π : List PStep} {k : DKind} (h : σ.DueP d (π, k, o)) : σ.Due d o := by
  generalize e : (π, k, o) = x at h
  induction h generalizing π k o with
  | tuple hi _ ih => cases e; exact .tuple (List.mem_of_getElem? hi) (ih rfl)
  | variant ha hj _ ih => cases e; exact .variant ha (List.mem_of_getElem? hj) (ih rfl)
  | ex _ ih => cases e; exact .ex (ih rfl)
  | nom0 ha h0 hj _ ih =>
    cases e; rw [NomAlt.inst0] at hj; exact .nom ha (List.mem_of_getElem? hj) (ih rfl)
  | nomEx ha _ hj _ ih => cases e; exact .nom ha (List.mem_of_getElem? hj) (ih rfl)
  | ptr _ ih => cases e; exact .ptr (ih rfl)
  | pin _ ih => subst e; exact .pin (ih rfl)
  | cont _ ih => subst e; exact .cont (ih rfl)
  | here h => cases e; exact .here h
  | hereTop h hn => cases e; exact .hereTop h hn
  | content _ ih => cases e; exact .content (ih rfl)

theorem Share.Due.posn (h : σ.Due d o) : ∃ π k, σ.DueP d (π, k, o) := by
  induction h with
  | tuple hm _ ih =>
    obtain ⟨π, k, h⟩ := ih; obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm; exact ⟨_, k, .tuple hi h⟩
  | variant ha hm _ ih =>
    obtain ⟨π, k, h⟩ := ih; obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm; exact ⟨_, k, .variant ha hj h⟩
  | ex _ ih => obtain ⟨π, k, h⟩ := ih; exact ⟨_, k, .ex h⟩
  | nom ha hm _ ih =>
    rename_i alt γs _ _ _
    obtain ⟨π, k, h⟩ := ih; obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
    rcases Nat.eq_zero_or_pos alt.exCount with h0 | hpos
    · rw [NomAlt.inst_zero h0 γs] at hj; exact ⟨_, k, .nom0 ha h0 hj h⟩
    · exact ⟨_, k, .nomEx ha hpos hj h⟩
  | ptr _ ih => obtain ⟨π, k, h⟩ := ih; exact ⟨_, k, .ptr h⟩
  | pin _ ih => obtain ⟨π, k, h⟩ := ih; exact ⟨π, k, .pin h⟩
  | cont _ ih => obtain ⟨π, k, h⟩ := ih; exact ⟨π, k, .cont h⟩
  | here h => exact ⟨_, _, .here h⟩
  | hereTop h hn => exact ⟨_, _, .hereTop h hn⟩
  | content _ ih => obtain ⟨π, k, h⟩ := ih; exact ⟨_, k, .content h⟩

/-- Live-existential settlement at `Le`: every due along a path whose existential witnesses are all
    alive in `v` is settled in `Le v`. -/
def Share.SettlesLive [LeafLe W K] (v : W) (σ : Share A K B) : Prop :=
  ∀ π k C P, (π, k, (C, P)) ∈ σ.duesP (dead v) → PStep.ExAlive π → v ⊩ C ≤ P

theorem Share.Settles.settlesLive [LeafLe W K] {v : W} {σ : Share A K B} (h : σ.Settles v) : σ.SettlesLive v :=
  fun _ _ _ _ hm _ => h _ hm.due

/-- The paying clause in `X`: each due is `X`-settled, or paid by the arrow at its own position and kind. -/
def PayCl (X : Rel W A K B) (w : W) (σ τ : Share A K B) : Prop :=
  ∀ v, w ≤ v → ∀ π k C P, (π, k, (C, P)) ∈ σ.duesP (dead v) →
    X v C P ∨ ∃ C' P', (π, k, (C', P')) ∈ τ.duesP (dead v) ∧ X v C C' ∧ X v P' P

theorem PayCl.mono {X Y : Rel W A K B} (hXY : X ≤ Y) {w : W} {σ τ : Share A K B} (h : PayCl X w σ τ) :
    PayCl Y w σ τ := fun v hv π k C P hm => (h v hv π k C P hm).imp (fun h => hXY _ _ _ h)
  fun ⟨C', P', hm', h1, h2⟩ => ⟨C', P', hm', hXY _ _ _ h1, hXY _ _ _ h2⟩

theorem PayCl.future {X : Rel W A K B} {w v : W} {σ τ : Share A K B} (h : PayCl X w σ τ) (hv : w ≤ v) :
    PayCl X v σ τ :=
  fun u hu => h u (hv.trans hu)

theorem PayCl.trans {X : Rel W A K B} {v : W} {σ τ ρ : Share A K B}
    (TrX : ∀ u, v ≤ u → ∀ x y z : Share A K B, X u x y → X u y z → X u x z)
    (h₁ : PayCl X v σ τ) (h₂ : PayCl X v τ ρ) : PayCl X v σ ρ := by
  intro u hu π k C P hm
  rcases h₁ u hu π k C P hm with hCP | ⟨C', P', hm', hCC, hPP⟩
  · exact .inl hCP
  rcases h₂ u hu π k C' P' hm' with h' | ⟨C'', P'', hm'', h1, h2⟩
  · exact .inl (TrX u hu _ _ _ (TrX u hu _ _ _ hCC h') hPP)
  · exact .inr ⟨C'', P'', hm'', TrX u hu _ _ _ hCC h1, TrX u hu _ _ _ h2 hPP⟩

end DuesP

end BorrowCheck.BL
