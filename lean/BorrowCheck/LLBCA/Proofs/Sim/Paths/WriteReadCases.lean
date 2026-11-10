module

public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A give-back either preserves an endpoint or transfers it from the ended
borrow's current value to the restored value at the loan. -/
inductive Env.GivenBack (π_b π_l source target : Path) : Prop where
  | same : target = source → Env.GivenBack π_b π_l source target
  | moved : ∀ {Q Q' : PathElems},
      source = π_b ++ (.deref :: Q) →
      target = π_l ++ Q' →
      PathElems.branches Q' = PathElems.branches Q →
      Env.GivenBack π_b π_l source target

theorem Write.read_cases {source new target r : Value} {P R : PathElems}
    (hwrite : Write source P new target) (hread : Read target R r) :
    (PathElems.Disjoint P R ∧ Read source R r) ∨
    (∃ S, R = P ++ S ∧ Read new S r) ∨
    (∃ S, P = R ++ S ∧ S ≠ [] ∧
      ∃ old, Read source R old ∧ Write old S new r) := by
  rcases Classical.em (P <+: R) with hprefix | hprefix
  · obtain ⟨S, rfl⟩ := hprefix
    right
    left
    refine ⟨S, rfl, ?_⟩
    obtain ⟨mid, hmid, hrest⟩ := hread.split
    have hmidEq : mid = new := Read.det hmid (Write.readback hwrite)
    subst mid
    exact hrest
  · rcases Classical.em (R <+: P) with hprefix' | hprefix'
    · obtain ⟨S, rfl⟩ := hprefix'
      have hS : S ≠ [] := by
        rintro rfl
        exact hprefix (by simp)
      right
      right
      obtain ⟨old, out, hreadOld, hwriteOld, hwriteOuter⟩ := Write.split hwrite
      refine ⟨S, rfl, hS, old, hreadOld, ?_⟩
      have hreadBack : Read target R out := Write.readback hwriteOuter
      have heq := Read.det hread hreadBack
      subst out
      exact hwriteOld
    · exact Or.inl ⟨⟨hprefix, hprefix'⟩,
        (Write.read_disjoint_value hwrite ⟨hprefix, hprefix'⟩).mp hread⟩

theorem EnvWrite.read_cases {Ω Ω' : Env} {p q : Path} {new r : Value}
    (hwrite : EnvWrite Ω p new Ω') (hread : EnvRead Ω' q r) :
    (Path.Disjoint p q ∧ EnvRead Ω q r) ∨
    (∃ S, q = p ++ S ∧ Read new S r) ∨
    (∃ S, p = q ++ S ∧ S ≠ [] ∧
      ∃ old, EnvRead Ω q old ∧ Write old S new r) := by
  cases hwrite with
  | @base source target hlook hwriteValue hΩ =>
      subst Ω'
      cases hread with
      | @base root hlook' hreadValue =>
          by_cases hpos : p.pos = q.pos
          · have hroot : root = target := by
              rw [← hpos] at hlook'
              exact Option.some.inj (hlook'.symm.trans (Env.lookup_update_self hlook))
            subst root
            rcases hwriteValue.read_cases hreadValue with
              ⟨hdisj, hsource⟩ | ⟨S, hq, hnew⟩ | ⟨S, hp, hS, old, hold, hwriteOld⟩
            · exact Or.inl ⟨⟨fun hp => hdisj.1 hp.2, fun hp => hdisj.2 hp.2⟩,
                EnvRead.base (by rw [← hpos]; exact hlook) hsource⟩
            · exact Or.inr (Or.inl ⟨S, by
                cases p; cases q; cases hpos; cases hq; rfl, hnew⟩)
            · exact Or.inr (Or.inr ⟨S, by
                cases p; cases q; cases hpos; cases hp; rfl,
                hS, old, EnvRead.base (by rw [← hpos]; exact hlook) hold, hwriteOld⟩)
          · have hsourceLook : Ω.lookup q.pos = some root := by
              rw [Env.lookup_update_ne hpos] at hlook'
              exact hlook'
            exact Or.inl ⟨Path.disjoint_of_pos_ne hpos, EnvRead.base hsourceLook hreadValue⟩

end BorrowCheck.LLBCA

end
