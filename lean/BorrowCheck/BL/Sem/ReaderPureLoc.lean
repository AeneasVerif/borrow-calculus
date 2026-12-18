module

public import BorrowCheck.BL.Sem.SeenIROwnLoc
public import BorrowCheck.BL.Sem.ReadOrderLoc

@[expose] public noncomputable section

/-! L4, located: reader-free facts the new reader took from the old reader's files (`SeenZValLoc`,
    `SeenZCellLoc`, `SeenZCrossLoc`), stated over `ResCore.StopZ` at the focus itself. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

/-- `SeenZValLoc:25`. -/
theorem list_forall₂_get? {α β : Type} {R : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β} {j : Nat} {y : β},
    List.Forall₂ R l₁ l₂ → l₂[j]? = some y → ∃ x, l₁[j]? = some x ∧ R x y
  | _, _, _, _, .nil, h => by simp at h
  | x :: _, _ :: _, 0, _, .cons r _, h => by simp at h; exact ⟨x, rfl, h ▸ r⟩
  | _ :: _, _ :: _, j + 1, _, .cons _ t, h => by simpa using list_forall₂_get? t (by simpa using h)

/-- `SeenZValLoc:32`, `keep` case. -/
theorem shape_leaf {w : World} {σ₀ σc : Share CAtom K B}
    (hc : (∃ k, σc = .val k) ∨ ∃ n ats b, σc = .fn n ats b) (hst : StopZ w σ₀) (hb : w ⊩ σ₀ ≤ʳ σc) :
    (∃ k, σ₀ = .val k) ∨ (∃ L, σ₀ = .empty L) ∨ ∃ k ats b, σ₀ = .fn (.decl k) ats b := by
  have m := leR_iff.1 hb w le_rfl
  rcases stop_hdR hst with ⟨L, h⟩ | ⟨V, a, L, -, -, h⟩ | ⟨C, P, e, κ, -, -, h⟩ | ⟨k, rfl⟩ | ⟨L, rfl⟩ | ⟨σs, rfl⟩ |
    ⟨b', n, σs, rfl⟩ | ⟨b', τ, rfl⟩ | ⟨L, rfl⟩ | ⟨k, ats, b', rfl⟩ | ⟨ats, b', n, σs, rfl⟩
  all_goals first
    | exact .inl ⟨_, rfl⟩
    | exact .inr (.inl ⟨_, rfl⟩)
    | exact .inr (.inr ⟨_, _, _, rfl⟩)
    | (exfalso; rcases hc with ⟨k, rfl⟩ | ⟨n, ats, b, rfl⟩ <;> (rw [h] at m; simp [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow] at m))
    | (exfalso; rcases hc with ⟨k, rfl⟩ | ⟨n, ats, b, rfl⟩ <;> simp [Share.hdR, Head.ofEx, Head.MatchR, Head.MatchS, Head.hollow] at m)

/-- `SeenZCrossLoc:98`. -/
theorem ref_hollow {w : World} {V : Share CAtom K B} {b : CAtom} {L : Layout B} (hb : b.atom ∉ w.dead) :
    (Share.life (.read V) b (.none L) : Share CAtom K B).hollow (Worlds.dead w) = false := by
  simp [Share.hollow, dead_false hb]

/-- `SeenZValLoc:82`. -/
theorem rd_le {w : World} {k : B} {ρ V : Share CAtom K B} {b b' : CAtom} {L : Layout B} (hb : b.atom ∉ w.dead)
    (h : w ⊩ Share.life (.read ρ) b' (.none L) ≤ʳ .life (.read V) b (.none L)) :
    w ⊩ .ptr k (.life (.read ρ) b' (.none L)) ≤ₕ .ptr k (.life (.read V) b (.none L)) := by
  obtain ⟨U', a', e, -, hU'⟩ := flatX_leR_read (σ := (Share.life (.read ρ) b' (.none L) : Share CAtom K B))
    .rd (fun _ _ h => by cases h) (fun h => by cases h) hb h
  simp only [Share.life.injEq, Access.read.injEq] at e
  obtain ⟨rfl, rfl, -⟩ := e
  refine leHf_ptr (leHf_read hU' fun v hv hd => ?_)
  by_contra hna
  have hnv : b.atom ∉ v.dead := fun h' => hna (World.dead_iff.mpr h')
  obtain ⟨_, _, e', ha'', -⟩ := flatX_leR_read
    .rd (fun _ _ h => by cases h) (fun h => by cases h) hnv (leR_mono h hv)
  cases e'
  exact ha'' (World.dead_iff.mp hd)

/-- `SeenZValLoc:97`. -/
theorem leS_rd {k : B} {ρ V : Share CAtom K B} {b b' : CAtom} {L : Layout B} {x : Loc} :
    alive b.atom ∗ lerF ((.life (.read ρ) b' (.none L), x) : LCode Loc K B) (.life (.read V) b (.none L), x) ⊢@{T}
      leS (.ptr k (.life (.read ρ) b' (.none L))) (.ptr k (.life (.read V) b (.none L))) := by
  unfold alive lerF leS
  exact (sep_mono_right fact_elim).trans (now_sep_now.trans ((now_mono fun w h => rd_le h.1 h.2.2).trans
    (fact_of_stable fun _ _ hv h => leHf_mono h hv)))

/-- `SeenZValLoc:104`. -/
theorem copyLive_alive {σ : Share CAtom K B} {b : CAtom} (h : σ.CopyRd b) :
    copyLiveN (GF := GF) (Loc := Loc) σ ⊢@{T} alive b.atom := by
  unfold copyLiveN alive
  exact now_mono fun _ hw => hw b h

/-- `SeenZValLoc:109`. -/
theorem copyLive_mono {σ τ : Share CAtom K B} (h : ∀ b, τ.CopyRd b → σ.CopyRd b) :
    copyLiveN (GF := GF) (Loc := Loc) σ ⊢@{T} copyLiveN τ :=
  now_mono fun _ hw b hb => hw b (h b hb)

end BorrowCheck.BL.ResCore
