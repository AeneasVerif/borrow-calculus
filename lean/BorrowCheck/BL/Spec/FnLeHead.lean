module

public import BorrowCheck.BL.Spec.Order

@[expose] public section

set_option linter.unusedSectionVars false

/-! L0: below a pointer type, a share's head is absurd or a function node of the same shape. -/

namespace BorrowCheck.BL

section Head
variable {W : Type*} {A : Type} {K B : Type*} [Worlds W A] [Leaf K B] [LeafLe W K] {w : W}

/-- Below a pointer type the head is absurd or a function node of the same shape, of the pointer nodes' order. -/
theorem le_fnTy_head {σ : Share A K B} {k : K} {ats : List A} {b : B}
    (h : w ⊩ σ ≤ .fn (.ty k) ats b) :
    (σ.hd (Worlds.dead w)).isAbsurd = true ∨
      ∃ n xs, σ.hd (Worlds.dead w) = .fn n xs b ∧ FnNode.Le w n xs (.ty k) ats := by
  have m := ((le_iff.1 h) w le_rfl).1
  cases ha : (σ.hd (Worlds.dead w)).isAbsurd
  · exact .inr ((Head.match_fn' ha).1 m)
  · exact .inl rfl

theorem le_fnDecl_fnTy {kw k : K} {xs ats : List A} {b' b : B}
    (h : w ⊩ (.fn (.decl kw) xs b' : Share A K B) ≤ .fn (.ty k) ats b) : b' = b ∧ FnServe.serves w kw xs k ats := by
  rcases le_fnTy_head h with e | ⟨n, ys, e, hn⟩
  · exact absurd e (by simp [Share.hd, Head.isAbsurd])
  · simp only [Share.hd, Head.fn.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨rfl, hn⟩

/-- A witness below a pointer type it serves from now on. -/
theorem fnDecl_le_fnTy {kw k : K} {xs ats : List A} {b : B} (h : ∀ v, w ≤ v → FnServe.serves v kw xs k ats) :
    w ⊩ (.fn (.decl kw) xs b : Share A K B) ≤ .fn (.ty k) ats b := by
  refine le_iff.2 fun v hv => ⟨?_, ?_, fun o ho => ?_⟩
  · exact (Head.match_fn' (h := Head.fn (.decl kw) xs b) rfl).2 ⟨_, _, rfl, h v hv⟩
  · exact .inr ⟨rfl, h v hv⟩
  · cases ho

/-- A pointer type below a pointer type it is included in from now on. -/
theorem fnTy_le_fnTy {k k' : K} {as as' : List A} {b : B} (h : ∀ v, w ≤ v → FnNode.Le v (.ty k) as (.ty k') as') :
    w ⊩ (.fn (.ty k) as b : Share A K B) ≤ .fn (.ty k') as' b := by
  refine le_iff.2 fun v hv => ⟨?_, ?_, fun o ho => ?_⟩
  · exact (Head.match_fn' (h := Head.fn (.ty k) as b) rfl).2 ⟨_, _, rfl, h v hv⟩
  · exact .inr ⟨rfl, h v hv⟩
  · cases ho

end Head

end BorrowCheck.BL
