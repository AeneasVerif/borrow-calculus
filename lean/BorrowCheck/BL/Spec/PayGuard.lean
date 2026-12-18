module

public import BorrowCheck.BL.Spec.Pay
public import BorrowCheck.BL.Spec.Congr

@[expose] public section

namespace BorrowCheck.BL

variable {W : Type*} {A : Type} {K B : Type*} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead)

/-- The guard of a position: the alternatives it passes, each with the steps below it. -/
def guardOf : List PStep → Guard
  | [] => []
  | .tup i :: π => (guardOf π).push (.tup i)
  | .alt n j :: π => ([], n) :: (guardOf π).push (.alt n j)
  | .ptr :: π => guardOf π
  | .content :: π => (guardOf π).push .content
  | .ex _ :: π => guardOf π

theorem Share.DueP.dueG {d : A → Bool} {σ : Share A K B} {π : List PStep} {k : DKind}
    {o : Share A K B × Share A K B} (h : (π, k, o) ∈ σ.duesP d) : (guardOf π, o) ∈ σ.duesG d := by
  change σ.DueP d (π, k, o) at h
  generalize e : (π, k, o) = x at h
  induction h generalizing π k o with
  | tuple hi _ ih => cases e; exact .tuple hi (ih rfl)
  | variant ha hj _ ih => cases e; exact .variant ha hj (ih rfl)
  | ex _ ih => cases e; have h := ih rfl; exact .ex h
  | nom0 ha h0 hj _ ih => cases e; rw [NomAlt.inst0] at hj; exact .nom ha hj (ih rfl)
  | nomEx ha _ hj _ ih => cases e; exact .nom ha hj (ih rfl)
  | ptr _ ih => cases e; have h := ih rfl; exact .ptr h
  | pin _ ih => subst e; exact .pin (ih rfl)
  | cont _ ih => subst e; exact .cont (ih rfl)
  | here h => cases e; exact .here h
  | hereTop h hn => cases e; exact .hereTop h hn
  | content _ ih => cases e; exact .content (ih rfl)

theorem Share.DueG.dueP {d : A → Bool} {σ : Share A K B} {g : Guard} {o : Share A K B × Share A K B}
    (h : (g, o) ∈ σ.duesG d) : ∃ π k, guardOf π = g ∧ (π, k, o) ∈ σ.duesP d := by
  change σ.DueG d (g, o) at h
  generalize e : (g, o) = x at h
  induction h generalizing g o with
  | tuple hi _ ih => cases e; obtain ⟨π, k, rfl, h⟩ := ih rfl; exact ⟨_, k, rfl, .tuple hi h⟩
  | variant ha hj _ ih => cases e; obtain ⟨π, k, rfl, h⟩ := ih rfl; exact ⟨_, k, rfl, .variant ha hj h⟩
  | @nom _ _ _ _ alt γs _ _ _ _ ha hj _ ih =>
    cases e; obtain ⟨π, k, rfl, h⟩ := ih rfl
    rcases Nat.eq_zero_or_pos alt.exCount with h0 | hpos
    · rw [NomAlt.inst_zero h0] at hj; exact ⟨_, k, rfl, .nom0 ha h0 hj h⟩
    · exact ⟨_, k, rfl, .nomEx ha hpos hj h⟩
  | ptr _ ih => subst e; obtain ⟨π, k, e, h⟩ := ih rfl; exact ⟨.ptr :: π, k, e, .ptr h⟩
  | pin _ ih => subst e; obtain ⟨π, k, e, h⟩ := ih rfl; exact ⟨π, k, e, .pin h⟩
  | ex _ ih => subst e; obtain ⟨π, k, e, h⟩ := ih rfl; exact ⟨.ex _ :: π, k, e, .ex h⟩
  | cont _ ih => subst e; obtain ⟨π, k, e, h⟩ := ih rfl; exact ⟨π, k, e, .cont h⟩
  | here h => cases e; exact ⟨[], .here, rfl, .here h⟩
  | hereTop h hn => cases e; exact ⟨[], .top, rfl, .hereTop h hn⟩
  | content _ ih => cases e; obtain ⟨π, k, rfl, h⟩ := ih rfl; exact ⟨_, k, rfl, .content h⟩

omit [LeafLe W K] in
theorem PayCl.chain {X Y : Rel W A K B} (hXY : ∀ v x y, X v x y → Y v x y) {w : W} {σ τ : Share A K B}
    (h : PayCl X w σ τ) :
    ∀ v, w ≤ v → ∀ x ∈ σ.duesG (dead v), Chain (Y v) (τ.duesUnder (dead v) x.1) x.2.1 x.2.2 := by
  rintro v hv ⟨g, C, P⟩ hx
  obtain ⟨π, k, rfl, hm⟩ := Share.DueG.dueP hx
  rcases h v hv π k C P hm with h | ⟨C', P', hm', h1, h2⟩
  · exact .base (hXY _ _ _ h)
  · exact .step (hXY _ _ _ h1) (Share.duesUnder_self (Share.DueP.dueG hm')) (.base (hXY _ _ _ h2))

end BorrowCheck.BL
