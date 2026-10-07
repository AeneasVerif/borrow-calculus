module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Normal

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Moving a subtree between paths

`reloc X Y ρ` moves the paths below `X` to the same suffix below `Y` and keeps
the others. Relocating reorganizations use it in both directions. -/

theorem Path.isPrefix_append (π : LLBC.Path) (R : LLBC.PathElems) : π.IsPrefix (π ++ R) :=
  ⟨rfl, ⟨R, rfl⟩⟩

theorem Path.eq_append_of_isPrefix {π ρ : LLBC.Path} (h : π.IsPrefix ρ) :
    ρ = π ++ ρ.projs.drop π.projs.length := by
  obtain ⟨hpos, R, hR⟩ := h
  obtain ⟨i, P⟩ := ρ
  simp only at hpos hR
  subst hpos hR
  simp
  rfl

theorem Path.append_assoc (π : LLBC.Path) (P Q : LLBC.PathElems) : π ++ P ++ Q = π ++ (P ++ Q) := by
  show (⟨π.pos, π.projs ++ P ++ Q⟩ : LLBC.Path) = ⟨π.pos, π.projs ++ (P ++ Q)⟩
  rw [List.append_assoc]

theorem Path.append_inj {π : LLBC.Path} {P Q : LLBC.PathElems} (h : π ++ P = π ++ Q) : P = Q := by
  have : π.projs ++ P = π.projs ++ Q := congrArg LLBC.Path.projs h
  exact List.append_cancel_left this

theorem Path.not_isPrefix_append_of_disjoint {π π' : LLBC.Path} (h : π.Disjoint π')
    (R : LLBC.PathElems) : ¬ π'.IsPrefix (π ++ R) := by
  intro hp
  obtain ⟨hpos, hpre⟩ := hp
  rcases List.prefix_or_prefix_of_prefix hpre ⟨R, rfl⟩ with h₁ | h₁
  · exact h.2 ⟨hpos, h₁⟩
  · exact h.1 ⟨hpos.symm, h₁⟩

theorem Path.disjoint_symm {π π' : LLBC.Path} (h : π.Disjoint π') : π'.Disjoint π :=
  ⟨h.2, h.1⟩

theorem Path.append_nil (π : LLBC.Path) : π ++ ([] : LLBC.PathElems) = π := by
  show (⟨π.pos, π.projs ++ []⟩ : LLBC.Path) = π
  simp

theorem not_isPrefix_of_strict {π ρ : LLBC.Path} {R : LLBC.PathElems} (hR : π = ρ ++ R)
    (hne : R ≠ []) : ¬ π.IsPrefix ρ := by
  intro hp
  obtain ⟨_, R', hR'⟩ := hp
  have hproj : π.projs = ρ.projs ++ R := congrArg LLBC.Path.projs hR
  rw [hproj, List.append_assoc] at hR'
  have := congrArg List.length hR'
  simp only [List.length_append] at this
  exact hne (List.eq_nil_of_length_eq_zero (by omega))

theorem prefix_snoc {P Q : LLBC.PathElems} {e : LLBC.PathElem} (h : P <+: Q ++ [e])
    (hn : ¬ P <+: Q) : P = Q ++ [e] := by
  rcases List.prefix_concat_iff.mp h with h' | h'
  · exact h'
  · exact absurd h' hn

/-- Move the paths below `X` to below `Y`. -/
noncomputable def reloc (X Y : LLBC.Path) (ρ : LLBC.Path) : LLBC.Path :=
  open Classical in
  if X.IsPrefix ρ then Y ++ ρ.projs.drop X.projs.length else ρ

theorem reloc_append (X Y : LLBC.Path) (R : LLBC.PathElems) : reloc X Y (X ++ R) = Y ++ R := by
  unfold reloc
  rw [if_pos (Path.isPrefix_append X R)]
  show Y ++ (X.projs ++ R).drop X.projs.length = _
  simp

theorem reloc_self (X Y : LLBC.Path) : reloc X Y X = Y := by
  have := reloc_append X Y []
  rwa [Path.append_nil, Path.append_nil] at this

theorem reloc_of_not {X Y ρ : LLBC.Path} (h : ¬ X.IsPrefix ρ) : reloc X Y ρ = ρ := by
  unfold reloc
  rw [if_neg h]

/-- Moving back: `reloc Y X` undoes `reloc X Y` unless `ρ` is below `Y` but not `X`. -/
theorem reloc_inv {X Y ρ : LLBC.Path} (h : X.IsPrefix ρ ∨ ¬ Y.IsPrefix ρ) :
    reloc Y X (reloc X Y ρ) = ρ := by
  by_cases hx : X.IsPrefix ρ
  · rw [Path.eq_append_of_isPrefix hx, reloc_append, reloc_append]
  · rcases h with h | h
    · exact absurd h hx
    · rw [reloc_of_not hx, reloc_of_not h]

theorem reloc_snoc (X Y ρ : LLBC.Path) (e : LLBC.PathElem) :
    reloc X Y (ρ ++ [e]) = reloc X Y ρ ++ [e] ∨ ρ ++ [e] = X := by
  by_cases hp : X.IsPrefix ρ
  · left
    have hρ := Path.eq_append_of_isPrefix hp
    rw [hρ, Path.append_assoc, reloc_append, reloc_append, Path.append_assoc]
  · by_cases hp' : X.IsPrefix (ρ ++ [e])
    · right
      have hpos : X.pos = ρ.pos := hp'.1
      have hpr := prefix_snoc hp'.2 (fun h' => hp ⟨hpos, h'⟩)
      obtain ⟨i, P⟩ := X
      obtain ⟨j, Q⟩ := ρ
      simp only at hpos hpr
      subst hpos hpr
      rfl
    · left
      rw [reloc_of_not hp, reloc_of_not hp']

theorem Path.length_append (π : LLBC.Path) (R : LLBC.PathElems) :
    (π ++ R).projs.length = π.projs.length + R.length := by
  show (π.projs ++ R).length = _
  simp

theorem Path.append_ne_self {π : LLBC.Path} {R : LLBC.PathElems} (hR : R ≠ []) : π ++ R ≠ π := by
  intro h
  have := congrArg (fun ρ : LLBC.Path => ρ.projs.length) h
  simp only [Path.length_append] at this
  exact hR (List.eq_nil_of_length_eq_zero (by omega))

end BorrowCheck.PL.Sim

end
