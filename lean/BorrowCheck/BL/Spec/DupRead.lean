module

public import BorrowCheck.BL.Spec.InvertLe
public import BorrowCheck.BL.Spec.SoundMove

@[expose] public section

/-! `Dup` read node by node: a copy step or a lender's `show` over a `Dup` content; the copy route (`CopyRd`). -/

namespace BorrowCheck.BL

variable {A K B : Type} [Leaf K B]

/-- `a` is the lifetime of a shared reference on a copy route of `σ` (the route stops at the pointer and passes
    through a lender's `show`). -/
inductive Share.CopyRd : Share A K B → A → Prop
  | rd {b : B} {T : Share A K B} {a : A} {L : Layout B} : CopyRd (.ptr b (.life (.read T) a (.none L))) a
  | tuple {σs : List (Share A K B)} {σ : Share A K B} {a : A} : σ ∈ σs → CopyRd σ a → CopyRd (.tuple σs) a
  | variant {b : B} {alts : List (Nat × List (Share A K B))} {al : Nat × List (Share A K B)} {σ : Share A K B} {a : A} :
      al ∈ alts → σ ∈ al.2 → CopyRd σ a → CopyRd (.variant b alts) a
  | nom {b : B} {kc : K} {ats : List A} {σs : List (Share A K B)} {al : Nat × List (Share A K B)} {σ : Share A K B}
      {a : A} : al ∈ Leaf.unfold b kc ats σs → σ ∈ al.2 → CopyRd σ a → CopyRd (.nom b kc ats σs) a
  | «show» {a : A} {σ : Share A K B} {b : A} : CopyRd σ b → CopyRd (.life .show a σ) b

theorem Share.DupStep.cases {P : Share A K B → Prop} :
    ∀ {σ : Share A K B}, σ.DupStep P → σ.CopyStep P ∨ ∃ a σ', σ = .life .show a σ' ∧ P σ'
  | .val k, _ => .inl (.val k)
  | .fn n as b, _ => .inl (.fn n as b)
  | .tuple _, h => .inl (.tuple h)
  | .variant _ _, h => .inl (.variant h)
  | .nom _ _ _ _, h => .inl (.nom h.1 h.2)
  | .ptr _ (.life (.read _) _ (.none _)), h => .inl (.rd h)
  | .life .show a σ, h => .inr ⟨a, σ, rfl, h⟩
  | .empty _, h | .none _, h | .pin _ _, h | .ex _ _, h | .life .none _ _, h | .life (.edit _ _) _ _, h | .life (.read _) _ _, h => h.elim
  | .ptr _ (.val _), h | .ptr _ (.empty _), h | .ptr _ (.tuple _), h | .ptr _ (.variant _ _), h
  | .ptr _ (.ptr _ _), h | .ptr _ (.none _), h | .ptr _ (.pin _ _), h | .ptr _ (.ex _ _), h
  | .ptr _ (.nom _ _ _ _), h | .ptr _ (.fn _ _ _), h => h.elim
  | .ptr _ (.life .none _ _), h | .ptr _ (.life (.edit _ _) _ _), h | .ptr _ (.life .show _ _), h => h.elim
  | .ptr _ (.life (.read _) _ (.val _)), h | .ptr _ (.life (.read _) _ (.empty _)), h
  | .ptr _ (.life (.read _) _ (.tuple _)), h | .ptr _ (.life (.read _) _ (.variant _ _)), h
  | .ptr _ (.life (.read _) _ (.ptr _ _)), h | .ptr _ (.life (.read _) _ (.life _ _ _)), h
  | .ptr _ (.life (.read _) _ (.pin _ _)), h | .ptr _ (.life (.read _) _ (.ex _ _)), h
  | .ptr _ (.life (.read _) _ (.nom _ _ _ _)), h | .ptr _ (.life (.read _) _ (.fn _ _ _)), h => h.elim

namespace Share.Dup

theorem cases {σ : Share A K B} (h : σ.Dup) : σ.CopyStep Share.Dup ∨ ∃ a σ', σ = .life .show a σ' ∧ σ'.Dup :=
  (iff.1 h).cases

/-- Induction on the lenders' `show` nodes at the top of a `Dup` share. -/
theorem show_rec {P : Share A K B → Prop} (base : ∀ σ, σ.Dup → σ.CopyStep Share.Dup → P σ)
    (shw : ∀ a σ, σ.Dup → P σ → P (.life .show a σ)) : ∀ σ : Share A K B, σ.Dup → P σ
  | σ, h => by
    rcases h.cases with hs | ⟨a, σ', rfl, h'⟩
    · exact base σ h hs
    · exact shw a σ' h' (show_rec base shw σ' h')

end Share.Dup

end BorrowCheck.BL
