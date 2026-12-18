module

public import BorrowCheck.BL.Sem.CopyI
public import BorrowCheck.BL.Sem.CodeLoc
public import BorrowCheck.BL.Sem.RawI
public import BorrowCheck.BL.Sem.Mem
public import BorrowCheck.BL.Spec.Congr
public import BorrowCheck.BL.Spec.DupRead
public import BorrowCheck.BL.Spec.HerBudgetLaws

@[expose] public noncomputable section

/-! L4, located: facts of the orders used by the reader: flat codes (what a reader sees inside one island), firm types,
    a head-normal share below a live reader leaf, the order relations moved world-free, BC's copy in the reader's
    order. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.concreteInstances false

namespace BorrowCheck.BL

section Flat

variable {A K B : Type} [Leaf K B]

namespace Share

/-- Flat codes with frozen borrowers: what a reader sees inside one island. -/
inductive FlatCodeX : Share A K B → Prop
  | val (k : K) : FlatCodeX (.val k)
  | empty (L : Layout B) : FlatCodeX (.empty L)
  | tuple {σs : List (Share A K B)} : (∀ σ ∈ σs, FlatCodeX σ) → FlatCodeX (.tuple σs)
  | variant {b : B} {alts : List (Nat × List (Share A K B))} : (∀ a ∈ alts, ∀ σ ∈ a.2, FlatCodeX σ) →
      FlatCodeX (.variant b alts)
  | ptr {b : B} {σ : Share A K B} : FlatCodeX σ → FlatCodeX (.ptr b σ)
  | rd {U : Share A K B} {a : A} {L : Layout B} : FlatCodeX (.life (.read U) a (.none L))
  | pin {x : Nat} {σ : Share A K B} : FlatCodeX σ → FlatCodeX (.pin x σ)
  | edit {C P : Share A K B} {a : A} {L : Layout B} : FlatCodeX (.life (.edit C P) a (.none L))
  | fn (n : FnNode K) (ats : List A) (b : B) : FlatCodeX (.fn n ats b)

end Share

end Flat

end BorrowCheck.BL

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open Islands2 (Codes Laws)

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B]

local notation "T" => tProp GF (LCode Loc K B)

variable {σ τ U : Share CAtom K B} {a : CAtom} {ℓ ℓ' : Loc} {b : B} {L : Layout B} {v : World}

section ReadLe

variable {U₀ U₀' X : Share CAtom K B} {a a' : CAtom} {L L' : Layout B} {b : B}

theorem deadB_false {v : World} {a : CAtom} (h : a.atom ∉ v.dead) : Worlds.dead v a = false := by
  cases e : Worlds.dead v a
  · rfl
  · exact absurd (IslandsReal.dead_iff.mp e) h

/-- Below a live reader leaf, a share with a reader leaf's head reads a live reader leaf below. -/
theorem le_read_live (h : v ⊩ X ≤ .life (.read U₀) a (.none L))
    (hX : ∀ d, X.hd d = (Share.life (.read U₀') a' (.none L')).hd d) (ha : a.atom ∉ v.dead) :
    a'.atom ∉ v.dead ∧ v ⊩ U₀' ≤ʳ U₀ := by
  have m := (le_iff.1 h v le_rfl).1
  rw [hX, Share.hd_alive (deadB_false ha)] at m
  by_cases ha' : a'.atom ∈ v.dead
  · rw [Share.hd_dead (IslandsReal.dead_iff.mpr ha')] at m
    simp [Share.hd, Head.Match] at m
  · rw [Share.hd_alive (deadB_false ha')] at m
    simp only [Access.head, Head.Match] at m
    exact ⟨ha', m.2⟩

/-- A head-normal share below a live reader leaf is a reader leaf, or made as nobody. -/
theorem whnf_le_read (h : v ⊩ X ≤ .life (.read U₀) a (.none L)) (ha : a.atom ∉ v.dead)
    (hw : X.Whnf (Worlds.dead v)) :
    X.Void ∨ ∃ U₀' a', X = .life (.read U₀') a' (.none L) := by
  have m := (le_iff.1 h v le_rfl).1
  rw [Share.hd_alive (deadB_false ha)] at m
  simp only [Access.head, Share.layout_none] at m
  rcases hw.1 with hs | hs
  · cases X with
    | variant b alts => cases alts with
      | nil => exact .inl trivial
      | cons => simp [Share.hd, Head.Match] at m
    | nom => exact .inl trivial
    | pin => exact hs.elim
    | ex ats σ =>
      simp only [Share.hd] at m
      cases eh : σ.hd (Worlds.dead v) with
      | variant _ _ => rw [eh] at m; simp [Head.ofEx, Head.Match] at m
      | _ => exact .inl (Share.void_of_absurd hs hw.2 (by rw [Share.hd, eh]; rfl))
    | life π a₁ σ =>
      simp only [Share.Surface] at hs
      rw [Share.hd_alive hs] at m
      cases π with
      | none => simp [Head.Match] at m
      | edit C P =>
        by_cases hsl : σ.silent (Worlds.dead v) = true
        · simp [Access.head, hsl, Head.Match] at m
        · exact (hw.2 ⟨hs, by simpa using hsl⟩).elim
      | «show» => simp [Head.Match] at m
      | read T₁ =>
        cases σ with
        | none L₁ =>
          simp only [Head.Match] at m
          have e : L₁ = L := by simpa using m.1
          subst e; exact .inr ⟨T₁, a₁, rfl⟩
        | _ => exact .inl trivial
    | _ => simp [Share.hd, Head.Match] at m
  · have := Share.hd_silent (Worlds.dead v) X
    rw [hs] at this
    cases e : X.hd (Worlds.dead v) <;> rw [e] at m this <;> simp_all [Head.Match, Head.silent]

end ReadLe

theorem read_inv {w : World} {X T₀ : Share CAtom K B} (h : w ⊩ X ≤ .life (.read T₀) a (.none L)) (ha : a.atom ∉ w.dead)
    (hw : X.Whnf (Worlds.dead w)) :
    X.Void ∨ ∃ T' a', X = .life (.read T') a' (.none L) ∧ a'.atom ∉ w.dead ∧ w ⊩ T' ≤ʳ T₀ := by
  rcases whnf_le_read h ha hw with hv | ⟨T', a', rfl⟩
  · exact .inl hv
  · obtain ⟨h1, h2⟩ := le_read_live h (fun _ => rfl) ha
    exact .inr ⟨T', a', rfl, h1, h2⟩

theorem flatX_leR_read {w : World} {U : Share CAtom K B} (hf : σ.FlatCodeX) (hp : ∀ x σ', σ ≠ .pin x σ')
    (hv : ¬ σ.Void) (ha : a.atom ∉ w.dead) (h : w ⊩ σ ≤ʳ .life (.read U) a (.none L)) :
    ∃ U' a', σ = .life (.read U') a' (.none L) ∧ a'.atom ∉ w.dead ∧ w ⊩ U' ≤ʳ U := by
  have m := leR_iff.1 h w le_rfl
  have hda : Worlds.dead w a = false := by
    cases e : Worlds.dead w a
    · rfl
    · exact absurd (IslandsReal.dead_iff.mp e) ha
  cases hf with
  | pin _ => exact (hp _ _ rfl).elim
  | variant _ =>
    rename_i b' alts _
    cases alts with
    | nil => exact (hv trivial).elim
    | cons => simp_all [Share.hdR, Access.headR, Access.head, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, Head.layout, Head.isAbsurd]
  | rd =>
    rename_i U' a' L'
    cases hd : Worlds.dead w a'
    · simp_all [Share.hdR, Access.headR, Access.head, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, Head.layout, Head.isAbsurd]
      exact fun h' => by simp [IslandsReal.dead_iff.mpr h'] at hd
    · simp_all [Share.hdR, Access.headR, Access.head, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, Head.layout, Head.isAbsurd]
  | edit =>
    rename_i C P a' L'
    cases hd : Worlds.dead w a' <;> simp_all [Share.hdR, Access.headR, Access.head, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, Head.layout, Head.isAbsurd]
  | _ => simp_all [Share.hdR, Access.headR, Access.head, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, Head.layout, Head.isAbsurd]

theorem lerF_trans {c c' c'' : LCode Loc K B} : lerF (GF := GF) c c' ∗ lerF c' c'' ⊢@{T} lerF c c'' :=
  hence_sep.trans <| hence_mono <| now_sep_now.trans <| now_mono fun _ h => ⟨h.1.1.trans h.2.1, leR_trans h.1.2 h.2.2⟩

/-- A pointer node read-below a copyable type is below it in the owner's order (`LeHf`). -/
theorem leR_fn_copy {w : World} {n : FnNode K} {ats : List CAtom} {b₀ : B} (hT : τ.Dup)
    (h : w ⊩ (Share.fn n ats b₀ : Share CAtom K B) ≤ʳ τ) : w ⊩ (Share.fn n ats b₀ : Share CAtom K B) ≤ₕ τ := by
  revert h
  refine Share.Dup.show_rec (P := fun τ => w ⊩ (Share.fn n ats b₀ : Share CAtom K B) ≤ʳ τ →
    w ⊩ (Share.fn n ats b₀ : Share CAtom K B) ≤ₕ τ) (fun τ _hτ hs h => ?_)
    (fun _ _ _ ih h => leHf_show_of_le (ih (leR_show_iff.1 h))) τ hT
  have hdrop : (Share.fn n ats b₀ : Share CAtom K B).DroppableH w :=
    (Share.Leafy.noDue (.inr (.inr ⟨_, _, _, rfl⟩))).droppableH Share.droppable_fn
  have hl := layout_eq_of_leR h
  cases hs with
  | rd hk =>
    rename_i b' U a L
    cases ha : Worlds.dead w a
    · have m := leR_iff.1 h w le_rfl
      simp_all [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, Head.layout, Access.headR, Access.head]
    · exact leHf_ptr_of_dead hk hdrop ha (by rw [hl]; simp [Share.layout])
  | fn n' ats' b' =>
    refine leHf_of_le_leafy (le_iff.2 fun v hv => ⟨?_, leR_iff.1 h v hv, fun o ho => by simp at ho⟩)
      (.inr (.inr ⟨_, _, _, rfl⟩)) (.inr (.inr ⟨_, _, _, rfl⟩))
    have m := leR_iff.1 h v hv
    simpa [Share.hd, Share.hdR, Head.MatchR, Head.MatchS, Head.Match, Head.hollow] using m
  | variant _ =>
    rename_i b' alts' _
    have m := leR_iff.1 h w le_rfl
    cases alts' <;>
      simp_all [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, Head.layout, Share.layout]
  | nom hz _ =>
    rename_i b' kc ats σs' _
    have m := leR_iff.1 h w le_rfl
    rw [Share.hdR_nom hz] at m
    generalize Leaf.unfold b' kc ats σs' = alts at m
    cases alts <;>
      simp_all [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, Head.layout, Share.layout]
  | _ =>
    have m := leR_iff.1 h w le_rfl
    simp_all [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, Head.layout, Share.layout]

/-- A complete leaf read-below a copyable type is below it in the owner's order (a dead reader is silent). -/
theorem leR_leaf_copy {w : World} {x : Share CAtom K B} (hx : (∃ k, x = .val k) ∨ ∃ L₀, x = .empty L₀) (hT : τ.Dup)
    (h : w ⊩ x ≤ʳ τ) : w ⊩ x ≤ₕ τ := by
  revert h
  refine Share.Dup.show_rec (P := fun τ => w ⊩ x ≤ʳ τ → w ⊩ x ≤ₕ τ) (fun τ _hτ hs h => ?_)
    (fun _ _ _ ih h => leHf_show_of_le (ih (leR_show_iff.1 h))) τ hT
  have hdrop : x.DroppableH w := Share.NoDue.droppableH
    (fun d o ho => by rcases hx with ⟨k, rfl⟩ | ⟨L₀, rfl⟩ <;> cases ho)
    (Share.droppable_iff.2 fun v _ => by
      rcases hx with ⟨k, rfl⟩ | ⟨L₀, rfl⟩
      · exact ⟨fun o ho => by (simp only [Share.dues, Set.mem_ofPred_eq] at ho; cases ho), Share.complete_val⟩
      · exact ⟨fun o ho => by (simp only [Share.dues, Set.mem_ofPred_eq] at ho; cases ho), Share.complete_empty⟩)
  have hl := layout_eq_of_leR h
  cases hs with
  | rd hk =>
    rename_i b' U a L
    cases ha : Worlds.dead w a
    · have m := leR_iff.1 h w le_rfl
      rcases hx with ⟨k, rfl⟩ | ⟨L₀, rfl⟩ <;>
        simp_all [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, Head.layout, Access.headR, Access.head]
    · exact leHf_ptr_of_dead hk hdrop ha (by rw [hl]; simp [Share.layout])
  | val k' =>
    rcases hx with ⟨k, rfl⟩ | ⟨L₀, rfl⟩
    · refine leHf_of_le_leafy (le_iff.2 fun v hv => ⟨?_, leR_iff.1 h v hv, fun o ho => by simp at ho⟩)
        (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩)
      have m := leR_iff.1 h v hv
      simpa [Share.hd, Share.hdR, Head.MatchR, Head.MatchS, Head.Match, Head.hollow] using m
    · have m := leR_iff.1 h w le_rfl
      simp_all [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, Head.layout]
  | variant _ =>
    rename_i b' alts' _
    have m := leR_iff.1 h w le_rfl
    rcases hx with ⟨k, rfl⟩ | ⟨L₀, rfl⟩ <;> cases alts' <;>
      simp_all [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, Head.layout, Share.layout]
  | nom hz _ =>
    rename_i b' kc ats σs' _
    have m := leR_iff.1 h w le_rfl
    rw [Share.hdR_nom hz] at m
    generalize Leaf.unfold b' kc ats σs' = alts at m
    rcases hx with ⟨k, rfl⟩ | ⟨L₀, rfl⟩ <;> cases alts <;>
      simp_all [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, Head.layout, Share.layout]
  | _ =>
    have m := leR_iff.1 h w le_rfl
    rcases hx with ⟨k, rfl⟩ | ⟨L₀, rfl⟩ <;>
      simp_all [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow, Share.hollow, Head.layout, Share.layout]

/-- Every shared reference on a copy route of `σc` is live now. -/
def copyLiveN (σc : Share CAtom K B) : T := now fun w => ∀ b, σc.CopyRd b → b.atom ∉ w.dead

instance copyLiveN_persistent {σc : Share CAtom K B} : Persistent (copyLiveN (GF := GF) (Loc := Loc) σc) := now_persistent
instance copyLiveN_affine {σc : Share CAtom K B} : Affine (copyLiveN (GF := GF) (Loc := Loc) σc) := now_affine

section Copy

open BorrowCheck.BC (Copy TyVarCopy DeclCtx TyVarCtx Ty)
open BorrowCheck.BC FromBC

variable [Adts] {D : DeclCtx} {Δ : TyVarCtx} {τ τ' : Ty} {ι : Interp CAtom}

/-- BC's copy in the reader's order, at every world (from `copy_sound_wf`). -/
theorem copy_leR [AdtsDecls D] (hD : D.WellFormed) (hv : ∀ a, TyVarCopy Δ a → (ι.args.ty a).Dup)
    (h : Copy D Δ τ τ') (hf : τ.Formed D) : ∀ w : World, w ⊩ shareIn ι τ ≤ʳ shareIn ι τ' := fun w =>
  (Sound.copy_sound_wf (W := World) (A := CAtom) hD h hf ι w hv).1

end Copy

end BorrowCheck.BL.RawI
