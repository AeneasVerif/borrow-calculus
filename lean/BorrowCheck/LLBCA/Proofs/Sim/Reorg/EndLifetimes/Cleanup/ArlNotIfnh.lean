module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeepBot
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.InsideFolded
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport

/-!
# Activated content is never inside a folded value not hiding (round m32, w3)

R-ARL of `reports/bc3-w3-m31.md`: `Value.VisibleAlongUpToFolded` and `Value.VisibleAlong` stop at
activated reserved borrows and loans, so a position in their content
(`Value.InArlArbContent`) is never `Env.InsideFoldedNotHiding`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The activated node of `Value.InArlArbContent`. -/
def Value.IsActivated_m32w3 : Value → Prop
  | .activatedResBorrow .. | .activatedResLoan .. => True
  | _ => False

theorem Value.IsActivated_m32w3.not_vauf {u : Value} (h : u.IsActivated_m32w3) (X : PathElems) :
    ¬ u.VisibleAlongUpToFolded (.loan :: X) := by
  cases u with
  | activatedResBorrow => simp [Value.VisibleAlongUpToFolded]
  | activatedResLoan => simp [Value.VisibleAlongUpToFolded]
  | _ => exact h.elim

theorem Value.IsActivated_m32w3.not_visibleAlong {u : Value} (h : u.IsActivated_m32w3)
    (X : PathElems) : ¬ u.VisibleAlong (.loan :: X) := by
  cases u with
  | activatedResBorrow => simp [Value.VisibleAlong]
  | activatedResLoan => simp [Value.VisibleAlong]
  | _ => exact h.elim

/-- **A position in activated content is not inside a folded value not hiding** (round m32, w3):
    the visibility `Env.InsideFoldedNotHiding` reads, above the fold and from the fold down, does
    not cross an activated node's `loan` edge. -/
theorem Env.not_insideFoldedNotHiding_of_arl {Ω : Env} {π : Path} {b : BC.Binder} {root : Value}
    (hb : Ω.bindings[π.pos]? = some (b, root)) (harl : root.InArlArbContent π.projs)
    (α₀ : Lifetime) : ¬ Ω.InsideFoldedNotHiding π α₀ := by
  obtain ⟨Q₀, R, u, hP, hru, hu⟩ := harl
  have hact : u.IsActivated_m32w3 := by
    rcases hu with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · trivial
    · trivial
  rintro ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hπ, hvis, hrf, -, hυ, hS⟩
  obtain ⟨x, v, hbv, hv⟩ := hvis
  rw [hpos, hb] at hbv
  obtain rfl : v = root := (Prod.mk.inj (Option.some.inj hbv)).2.symm
  have hrf' : Read v π_f.projs (.adt T n false αs τs υs ηs ζ φ) := by
    cases hrf with
    | base hl hr =>
        have hl' : Ω.lookup π_f.pos = some v := by simp [Env.lookup, hpos, hb]
        rw [hl'] at hl
        cases hl
        exact hr
  rw [hπ] at hP
  rcases List.append_eq_append_iff.mp hP.symm with ⟨a', hf, hrest⟩ | ⟨c', hQ, hrest⟩
  · cases a' with
    | nil => simp at hrest
    | cons e a'' =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, -⟩ := hrest
        rw [hf] at hv
        exact hact.not_vauf a'' ((Read.visibleAlongUpToFolded_append hru _).mp hv).2
  · cases c' with
    | nil => simp at hrest
    | cons e c'' =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        rw [hQ] at hru
        obtain ⟨m, hm, hrest⟩ := Read.split hru
        obtain rfl := Read.det hm hrf'
        obtain ⟨d, hd, hdu⟩ := Read.cons_iff.mp hrest
        have hdυ : d = υ := Option.some.inj (hd.symm.trans hυ)
        subst hdυ
        exact hact.not_visibleAlong R (Value.visibleAlong_append_read hS hdu)

end BorrowCheck.LLBCA

end
