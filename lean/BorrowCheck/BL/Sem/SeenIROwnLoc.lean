module

public import BorrowCheck.BL.Sem.SeenIRStepLoc
public import BorrowCheck.BL.Sem.OwnCellI
public import BorrowCheck.BL.Sem.DnfYLoc
public import BorrowCheck.BL.Sem.OwnUnfLoc

@[expose] public noncomputable section

/-! L4, located: the owner's open over the new reader (`ownRR_open`) and the cell laws of `SeenIR` (the twins of
    `SeenI`'s `seen_field` … `seen_edit_x`). The reader-free facts of the old reader's files are restated, each naming
    its source line. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris Iris.BI Timed IslandsI
open RawI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]

local notation "T" => tProp GF (LCode Loc K B)

section Pure

/-- `ShrZAcceptLoc:106`. -/
theorem dead_false {w : World} {a : CAtom} (h : ¬ Islands.IWorld.dead w a.atom) : Worlds.dead w a = false := by
  cases hw : Worlds.dead w a
  · rfl
  · exact absurd (IslandsReal.dead_iff.mp hw) h

/-- `ShrZAcceptLoc:74`. -/
theorem leR_variant_cases {w : World} {σ : Share CAtom K B} {b : B} {alts : List (Nat × List (Share CAtom K B))}
    (h : w ⊩ σ ≤ʳ .variant b alts) :
    (∃ alts', σ.hdR (Worlds.dead w) = .variant b alts' ∧
      ∀ a ∈ alts', ∃ a' ∈ alts, a.1 = a'.1 ∧ List.Forall₂ (LeR w) a.2 a'.2) ∨
    ∃ L, σ.hdR (Worlds.dead w) = .absurd L := by
  have h₂ := leR_iff.1 h w le_rfl
  generalize σ.hdR (Worlds.dead w) = hh at h₂ ⊢
  cases alts with
  | nil =>
    simp only [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow] at h₂
    cases hh <;> simp_all [Head.isAbsurd]
  | cons a rest =>
    simp only [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow] at h₂
    cases hh <;> simp_all

/-- `SeenZAccLoc:43`. -/
def StopZ (w : World) : Share CAtom K B → Prop
  | .pin _ _ => False
  | .nom _ _ _ _ => False
  | .fn (.ty _) _ _ => False
  | .variant _ alts => ∃ n σs, alts = [(n, σs)]
  | .ex _ τ => ∃ b n σs, τ = .variant b [(n, σs)]
  | .life .none m _ => m.atom ∉ w.dead
  | .life .show _ _ => False
  | .life (.read _) _ σ => ∃ L, σ = .none L
  | .life (.edit _ _) e σ => (e.atom ∈ w.dead → (∃ L, σ = .none L) ∨ ∃ b U, σ = .life .none b U ∧ b.atom ∉ w.dead) ∧
      (e.atom ∉ w.dead → σ.hollow (Worlds.dead w) = true)
  | _ => True

/-- `SeenZCellLoc:22`. -/
theorem stop_hdR {w : World} : ∀ {σ : Share CAtom K B}, StopZ w σ →
    (∃ L, σ.hdR (Worlds.dead w) = .none L) ∨
    (∃ V a L, σ = .life (.read V) a (.none L) ∧ a.atom ∉ w.dead ∧ σ.hdR (Worlds.dead w) = .read V L) ∨
    (∃ C P e κ, σ = .life (.edit C P) e κ ∧ e.atom ∉ w.dead ∧ σ.hdR (Worlds.dead w) = .edit C P e κ κ.layout) ∨
    (∃ k, σ = .val k) ∨ (∃ L, σ = .empty L) ∨ (∃ σs, σ = .tuple σs) ∨ (∃ b n σs, σ = .variant b [(n, σs)]) ∨
    (∃ b τ, σ = .ptr b τ) ∨ (∃ L, σ = .none L) ∨ (∃ k ats b, σ = .fn (.decl k) ats b) ∨
    (∃ ats b n σs, σ = .ex ats (.variant b [(n, σs)]))
  | .val k, _ => .inr (.inr (.inr (.inl ⟨k, rfl⟩)))
  | .empty L, _ => .inr (.inr (.inr (.inr (.inl ⟨L, rfl⟩))))
  | .tuple σs, _ => .inr (.inr (.inr (.inr (.inr (.inl ⟨σs, rfl⟩)))))
  | .variant b alts, ⟨n, σs, e⟩ => by subst e; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, n, σs, rfl⟩))))))
  | .ptr b τ, _ => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, τ, rfl⟩)))))))
  | .none L, _ => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨L, rfl⟩))))))))
  | .fn (.decl k) ats b, _ => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k, ats, b, rfl⟩)))))))))
  | .ex ats τ, ⟨b, n, σs, e⟩ => by
    subst e
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨ats, b, n, σs, rfl⟩)))))))))
  | .life .none m P, h => .inl ⟨P.layout, by simp [Share.hdR, dead_false h]⟩
  | .life (.read V) a σ', ⟨L, e⟩ => by
    subst e
    by_cases ha : Islands.IWorld.dead w a.atom
    · exact .inl ⟨L, by simp [Share.hdR, IslandsReal.dead_iff.mpr ha]⟩
    · exact .inr (.inl ⟨V, a, L, rfl, ha, by simp [Share.hdR, dead_false ha]⟩)
  | .life (.edit C P) e σ', ⟨h1, h2⟩ => by
    by_cases he : Islands.IWorld.dead w e.atom
    · rcases h1 he with ⟨L, rfl⟩ | ⟨b, U, rfl, hb⟩
      · exact .inl ⟨L, by simp [Share.hdR, IslandsReal.dead_iff.mpr he]⟩
      · exact .inl ⟨U.layout, by simp [Share.hdR, IslandsReal.dead_iff.mpr he, dead_false hb]⟩
    · exact .inr (.inr (.inl ⟨C, P, e, σ', rfl, he, by simp [Share.hdR, dead_false he, h2 he]⟩))

/-- `SeenZCellLoc:49`. -/
theorem stop_tuple {w : World} {σ : Share CAtom K B} {τs : List (Share CAtom K B)} (hst : StopZ w σ)
    (hb : w ⊩ σ ≤ʳ .tuple τs) : ∃ σs, σ = .tuple σs ∧ List.Forall₂ (LeR w) σs τs := by
  have m := leR_iff.1 hb w le_rfl
  rcases stop_hdR hst with ⟨L, h⟩ | ⟨V, a, L, -, -, h⟩ | ⟨C, P, e, κ, -, -, h⟩ | ⟨k, rfl⟩ | ⟨L, rfl⟩ | ⟨σs, rfl⟩ |
    ⟨b, n, σs, rfl⟩ | ⟨b, τ, rfl⟩ | ⟨L, rfl⟩ | ⟨k, ats, b, rfl⟩ | ⟨ats, b, n, σs, rfl⟩
  all_goals first
    | exact ⟨_, rfl, leR_tuple_tuple hb⟩
    | (rw [h] at m; simp [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow] at m)
    | (simp [Share.hdR, Head.ofEx, Head.MatchR, Head.MatchS, Head.hollow] at m)

/-- `SeenZCellLoc:99`. -/
theorem stop_variant {w : World} {σ : Share CAtom K B} {b : B} {alts : List (Nat × List (Share CAtom K B))}
    (hst : StopZ w σ) (hb : w ⊩ σ ≤ʳ .variant b alts) :
    ∃ n σs τs, σ = .variant b [(n, σs)] ∧ (n, τs) ∈ alts ∧ List.Forall₂ (LeR w) σs τs := by
  rcases stop_hdR hst with ⟨L, h⟩ | ⟨V, a, L, -, -, h⟩ | ⟨C, P, e, κ, -, -, h⟩ | ⟨k, rfl⟩ | ⟨L, rfl⟩ | ⟨σs, rfl⟩ |
    ⟨b', n, σs, rfl⟩ | ⟨b', τ, rfl⟩ | ⟨L, rfl⟩ | ⟨k, ats, b', rfl⟩ | ⟨ats, b', n, σs, rfl⟩
  all_goals rcases leR_variant_cases hb with ⟨alts', hh, hall⟩ | ⟨L', hh⟩
  all_goals try first
    | (rw [h] at hh; cases hh)
    | (simp [Share.hdR, Head.ofEx] at hh; done)
  simp only [Share.hdR, Head.variant.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  obtain ⟨a', ha', hk, hf⟩ := hall (n, σs) (List.mem_singleton_self _)
  refine ⟨n, σs, a'.2, rfl, ?_, hf⟩
  rw [show a' = (n, a'.2) from Prod.ext hk.symm rfl] at ha'
  exact ha'

theorem ResF.head_show {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    {r_c X : Share CAtom K B} {s : Slot} {ℓ : Loc} (h : ResF f L D (r_c, ℓ) (.life .show s X))
    (hn : NoClaimTop r_c (.life .show s X)) : ∃ X_c, r_c = .life .show s X_c ∧ ResF f L D (X_c, ℓ) X := by
  cases h with
  | keep => exact ⟨X, rfl, .keep⟩
  | lend h' => exact ⟨_, rfl, h'⟩
  | claim => cases hn _ _ rfl

theorem ResF.head_ptrG {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    {r_c X : Share CAtom K B} {b : B} {ℓ : Loc} (h : ResF f L D (r_c, ℓ) (.ptr b X))
    (hn : NoClaimTop r_c (.ptr b X)) : ∃ X_c, r_c = .ptr b X_c := by
  cases h with
  | keep => exact ⟨X, rfl⟩
  | ptr _ _ => exact ⟨_, rfl⟩
  | claim => cases hn _ _ rfl

/-- The pointee of a pinned pointer unfolds at the pointer's target. -/
theorem ResF.ptr_child {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    {X R : Share CAtom K B} {b : B} {ℓ ℓ' : Loc} (hp : X.pinOf = some (LocGeom.addr ℓ'))
    (h : ResF f L D (.ptr b X, ℓ) R) : ∃ X', R = .ptr b X' ∧ ResF f L D (X, ℓ') X' ∧ X'.pinOf = X.pinOf := by
  cases X with
  | pin y X₀ =>
    simp only [Share.pinOf, Option.some.injEq] at hp
    subst hp
    obtain ⟨ρ, rfl, h'⟩ := ResF.inv_ptrAt rfl h
    exact ⟨_, rfl, .pin h', rfl⟩
  | _ => simp [Share.pinOf] at hp

/-- `whnf_cases` read at an unfolding `r` of the stored code `σ₀` (no claim kept on top): a live lender with its
    content unfolded, a stopping node `r`, a void stored code, or a hollow bound. -/
theorem whnf_casesU {w : World} {σ₀ r σ : Share CAtom K B} {ℓ₀ : Loc} {L : Slot → (Share CAtom K B × Loc) → Prop}
    {D : Atom → Prop} (hW : r.Whnf (Worlds.dead w)) (hb : w ⊩ r ≤ʳ σ) (h : Res L D (σ₀, ℓ₀) r)
    (hn : NoClaimTop σ₀ r) :
    (∃ a X X', σ₀ = .life .show a X ∧ r = .life .show a X' ∧ a.atom ∉ w.dead ∧ Res L D (X, ℓ₀) X') ∨
      StopZ w r ∨ (∀ ℓ : Loc, rawI (GF := GF) σ₀ ℓ ⊢@{T} False) ∨ σ.hollow (Worlds.dead w) = true := by
  obtain ⟨hs | hs, hg⟩ := hW
  · cases r with
    | pin => exact hs.elim
    | nom b k ats σs =>
      have e : σ₀ = .nom b k ats σs := by
        cases h with
        | keep => rfl
        | claim => cases hn _ _ rfl
      subst e
      exact .inr (.inr (.inl fun _ => by rw [rawI]))
    | fn n ats b =>
      cases n with
      | decl => exact .inr (.inl trivial)
      | ty k =>
        have e : σ₀ = .fn (.ty k) ats b := by
          cases h with
          | keep => rfl
          | claim => cases hn _ _ rfl
        subst e
        exact .inr (.inr (.inl fun _ => by rw [rawI]))
    | variant b alts =>
      obtain ⟨alts_c, rfl, hm⟩ := ResF.head_variant h hn
      rcases alts with _ | ⟨⟨n, σs⟩, _ | ⟨a₂, alts⟩⟩
      · simp only [List.map_nil, List.map_eq_nil_iff] at hm
        subst hm
        exact .inr (.inr (.inl fun _ => by rw [rawI, rawAltsI]))
      · exact .inr (.inl ⟨n, σs, rfl⟩)
      · rcases alts_c with _ | ⟨c₁, _ | ⟨c₂, cs⟩⟩
        · simp at hm
        · simp at hm
        · exact .inr (.inr (.inl fun _ => by rw [rawI, rawAltsI]))
    | ex ats τ =>
      cases τ with
      | variant b alts =>
        rcases alts with _ | ⟨⟨n, σs⟩, _ | ⟨a₂, rest⟩⟩
        · have e : σ₀ = .ex ats (.variant b []) := by
            cases h with
            | keep => rfl
            | claim => cases hn _ _ rfl
          subst e
          exact .inr (.inr (.inl fun _ => by rw [rawI_ex_variant, rawAltsI_at]; exact sep_elim_right))
        · exact .inr (.inl ⟨b, n, σs, rfl⟩)
        · have e : σ₀ = .ex ats (.variant b ((n, σs) :: a₂ :: rest)) := by
            cases h with
            | keep => rfl
            | claim => cases hn _ _ rfl
          subst e
          exact .inr (.inr (.inl fun _ => by rw [rawI_ex_variant, rawAltsI_at]; exact sep_elim_right))
      | _ =>
        cases h with
        | keep => exact .inr (.inr (.inl fun _ => by rw [rawI_ex_other (by intro _ _ e; cases e)]))
        | claim => cases hn _ _ rfl
    | life π a X =>
      have ha : a.atom ∉ w.dead := fun h => by
        simp only [Share.Surface] at hs; rw [IslandsReal.dead_iff.mpr h] at hs; cases hs
      cases π with
      | none => exact .inr (.inl ha)
      | «show» =>
        obtain ⟨X₀, rfl, hX⟩ := ResF.head_show h hn
        exact .inl ⟨a, X₀, X, rfl, rfl, ha, hX⟩
      | read V =>
        cases X with
        | none L => exact .inr (.inl ⟨L, rfl⟩)
        | _ =>
          obtain ⟨ρc, rfl, -⟩ := ResF.head_read h hn
          exact .inr (.inr (.inl fun _ => by rw [rawI]; intro _ h; cases h))
      | edit C P =>
        refine .inr (.inl ⟨fun h => (ha h).elim, fun _ => ?_⟩)
        have hsil : X.silent (Worlds.dead w) = true := by
          by_contra h
          exact hg ⟨by simpa [Share.Surface] using hs, by simpa using h⟩
        exact Share.hollow_of_silent hsil
    | _ => exact .inr (.inl trivial)
  · exact .inr (.inr (.inr (hollow_of_leR hb (Share.hollow_of_silent hs))))

theorem res_tuple_of {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {σ₀ : Share CAtom K B}
    {ρs : List (Share CAtom K B)} {ℓ : Loc} (h : Res L D (σ₀, ℓ) (.tuple ρs)) (hn : NoClaimTop σ₀ (.tuple ρs)) :
    ∃ σs, σ₀ = .tuple σs ∧ ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), Res L D (σs[i], LocGeom.field ℓ i) ρs[i] := by
  obtain ⟨σs, rfl, -⟩ := ResF.head_tuple h hn
  obtain ⟨ρs', e, hl, hc⟩ := ResF.inv_tuple h
  cases e
  exact ⟨σs, rfl, hl, hc⟩

theorem res_con_of {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {σ₀ : Share CAtom K B} {b : B}
    {n : Nat} {ρs : List (Share CAtom K B)} {ℓ : Loc} (h : Res L D (σ₀, ℓ) (.variant b [(n, ρs)]))
    (hn : NoClaimTop σ₀ (.variant b [(n, ρs)])) :
    ∃ σs, σ₀ = .variant b [(n, σs)] ∧ ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), Res L D (σs[i], LocGeom.cfield ℓ n i) ρs[i] := by
  obtain ⟨alts, rfl, hm⟩ := ResF.head_variant h hn
  rcases alts with _ | ⟨⟨n₀, σs⟩, _ | ⟨_, _⟩⟩
  · simp at hm
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
    subst hm
    obtain ⟨ρs', e, hl, hc⟩ := ResF.inv_con h
    cases e
    exact ⟨σs, rfl, hl, hc⟩
  · simp at hm

/-- `SeenZCellLoc:142`. -/
theorem ptr_leR {w : World} {b b' : B} {X τ : Share CAtom K B}
    (hn : Leaf.isRef (K := K) b = false ∨ τ.hollow (Worlds.dead w) = false)
    (h : w ⊩ .ptr b' X ≤ʳ .ptr b τ) : b' = b ∧ w ⊩ X ≤ʳ τ := by
  have m := leR_iff.1 h w le_rfl
  simp only [Share.hdR, Head.MatchR, Head.MatchS] at m
  rcases m with ⟨hh, -⟩ | ⟨e, -, hl | ⟨hr, hh, -⟩⟩
  · rcases hn with hn | hn <;> simp [Head.hollow, hn] at hh
  · exact ⟨e, hl⟩
  · rcases hn with hn | hn
    · rw [hn] at hr; cases hr
    · rw [hn] at hh; cases hh

/-- `shape_ptr`'s (`SeenZCellLoc:157`) `keep` case. -/
theorem stop_ptr {w : World} {σ₀ : Share CAtom K B} {b : B} {τ : Share CAtom K B}
    (hn : Leaf.isRef (K := K) b = false ∨ τ.hollow (Worlds.dead w) = false) (hst : StopZ w σ₀)
    (hb : w ⊩ σ₀ ≤ʳ .ptr b τ) : ∃ X, σ₀ = .ptr b X ∧ w ⊩ X ≤ʳ τ ∧ X.layout = τ.layout := by
  have hH : (Head.ptr b τ : Head CAtom K B).hollow (Worlds.dead w) = false := by
    rcases hn with hn | hn <;> simp [Head.hollow, hn]
  have m := leR_iff.1 hb w le_rfl
  rcases m with ⟨hh, -⟩ | m
  · simp only [Share.hdR] at hh; rw [hH] at hh; cases hh
  rcases stop_hdR hst with ⟨L, h⟩ | ⟨V, a, L, -, -, h⟩ | ⟨C, P, e, κ, -, -, h⟩ | ⟨k, rfl⟩ | ⟨L, rfl⟩ | ⟨σs, rfl⟩ |
    ⟨b', n, σs, rfl⟩ | ⟨b', X, rfl⟩ | ⟨L, rfl⟩ | ⟨k, ats, b', rfl⟩ | ⟨ats, b', n, σs, rfl⟩
  all_goals try (rw [h] at m; simp [Share.hdR, Head.MatchS] at m)
  all_goals try (simp [Share.hdR, Head.ofEx, Head.MatchS] at m; done)
  obtain ⟨rfl, hX⟩ := ptr_leR hn hb
  exact ⟨X, rfl, hX, layout_eq_of_leR hX⟩

/-- `SeenZCrossLoc:25`. -/
theorem stop_edit {w : World} {σ₀ : Share CAtom K B} {C P σ : Share CAtom K B} {m : CAtom} (hm : m.atom ∉ w.dead)
    (hst : StopZ w σ₀) (hb : w ⊩ σ₀ ≤ʳ .life (.edit C P) m σ) :
    ∃ C₀ P₀ e κ, σ₀ = .life (.edit C₀ P₀) e κ ∧ e.atom ∉ w.dead ∧ w ⊩ C₀ ≤ʳ C ∧
      ∀ v : World, w ≤ v → Worlds.dead v e = true → Worlds.dead v m = true := by
  have hd : (Share.life (.edit C P) m σ).hdR (Worlds.dead w) =
      if σ.hollow (Worlds.dead w) then .edit C P m σ σ.layout else .absurd σ.layout := by
    simp [Share.hdR, dead_false hm]
  have m' := leR_iff.1 hb w le_rfl
  rw [hd] at m'
  rcases stop_hdR hst with ⟨L, h⟩ | ⟨V, a, L, -, -, h⟩ | ⟨C₀, P₀, e, κ, rfl, he, h⟩ | ⟨k, rfl⟩ | ⟨L, rfl⟩ | ⟨σs, rfl⟩ |
    ⟨b', n, σs, rfl⟩ | ⟨b', X, rfl⟩ | ⟨L, rfl⟩ | ⟨k, ats, b', rfl⟩ | ⟨ats, b', n, σs, rfl⟩
  all_goals try (rw [h] at m')
  all_goals try (split at m' <;> simp [Share.hdR, Head.ofEx, Head.MatchR, Head.MatchS, Head.hollow, Head.isAbsurd] at m'; done)
  split at m'
  · simp only [Head.MatchR, Head.MatchS, Head.hollow, Bool.false_eq_true, false_and, false_or] at m'
    exact ⟨C₀, P₀, e, κ, rfl, he, m'.2.1, m'.2.2.2.2⟩
  · simp [Head.MatchR, Head.MatchS, Head.hollow, Head.isAbsurd] at m'

theorem not_hid_of_dead_imp {w : World} {e m : CAtom}
    (hm : m.atom ∉ w.dead) (hmh : m.atom ∉ w.hid)
    (hdom : ∀ v : World, w ≤ v → Worlds.dead v e = true → Worlds.dead v m = true) :
    e.atom ∉ w.hid := by
  intro heh
  have hdm : m.atom ∈ (w.kill {e.atom}).dead :=
    IslandsReal.dead_iff.1 (hdom (w.kill {e.atom}) (w.le_kill {e.atom})
      (IslandsReal.dead_iff.2 ⟨e.atom, .inr rfl, w.le_refl _⟩))
  obtain ⟨c, hc | rfl, hmc⟩ := hdm
  · exact hm (w.dead_down hmc hc)
  · exact hmh (w.hid_down hmc heh)

theorem openable_at {w : World} {a : Atom} (h : a ∉ w.dead) (hh : a ∉ w.hid) :
    now (· = w) ⊢@{T} openable a :=
  now_mono fun _ e => e ▸ ⟨h, hh⟩

/-- `SeenZCrossLoc:77`. -/
theorem edit_hollow {w : World} {C P σ : Share CAtom K B} {m : CAtom} (hm : m.atom ∉ w.dead) :
    ((Share.life (.edit C P) m σ).hdR (Worlds.dead w)).hollow (Worlds.dead w) = false := by
  simp only [Share.hdR, dead_false hm, Bool.false_eq_true, ↓reduceIte, Access.headR]
  split <;> rfl

/-- `SeenZCrossLoc:430`. -/
theorem lerF_atZ {w : World} {σ τ : Share CAtom K B} {x : Loc} (h : w ⊩ σ ≤ʳ τ) :
    now (· = w) ⊢@{T} lerF ((σ, x) : LCode Loc K B) (τ, x) :=
  (now_mono fun _ e => e ▸ le_rfl).trans ((fact_of_stable (ν := fun v : World => w ≤ v)
    fun _ _ h₁ h₂ => _root_.le_trans h₂ h₁).trans (fact_mono fun _ hv => ⟨rfl, leR_mono h hv⟩))

end Pure

section Own

variable [IslandsTokBind GF (LCode Loc K B)] [IslandsG GF (LCode Loc K B) interpI]
  [IslandsO GF (LCode Loc K B) interpI] [IslandsEx GF (LCode Loc K B) interpI]
  [IslandsIdxTok GF (LCode Loc K B) interpI]

variable {Bk : T} {u : Finset Atom} {σ τ C P : Share CAtom K B} {a : CAtom} {ℓ : Loc} {b : B} {L : Layout B}

/-- `SeenZAllLoc:166`. -/
theorem whnfN_tag {σ : Share CAtom K B} : whnfN σ ⊢@{T} ∃ w, ⌜σ.Whnf (Worlds.dead w)⌝ ∧ now (· = w) := by
  unfold whnfN; exact now_tag

/-- `own_whnfR` at the unfolding: the stored code `σ₀` (deeply normal, no pin on top) held raw, its unfolding `r`
    through a held log head-normal and below the type. -/
theorem own_whnfU [IslandsFin GF (LCode Loc K B) interpI] {g : Option ℚ} {τ : Share CAtom K B} {ℓ : Loc} :
    ownO g τ ℓ ⊢@{T} upd iprop(∃ σ₀ r Zs Ds,
      ⌜(∀ x υ, σ₀ ≠ .pin x υ) ∧
        Islands2.Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σ₀, ℓ) : LCode Loc K B) (r, ℓ) ∧
        ∃ d : CAtom → Bool, (∀ e : Slot, e.atom ∈ Ds → d e = true) ∧ σ₀.dnf d = true⌝ ∧
      (now (fun w : World => ∀ m ∈ Ds, m ∈ w.dead) ∗ evLog Zs Ds ∗ leF ((r, ℓ) : LCode Loc K B) (τ, ℓ) ∗
        whnfN r ∗ rawO g σ₀ ℓ)) := by
  cases g with
  | none =>
    rw [ownO_none]
    iintro HO
    imod (own_dnfW (GF := GF) (τ := τ) (ℓ := ℓ)) $$ HO with ⟨%σ₀, %r, %Zs, %Ds, %⟨hp, -, hu, hd⟩, #HD, HE, #Hle, #Hr, HR⟩
    imodintro
    iexists σ₀, r, Zs, Ds
    isplit; ipureintro; exact ⟨hp, hu, hd⟩
    isplitl []; iexact HD
    isplitl [HE]; iexact HE
    isplitl []; iexact Hle
    isplitl []; iexact Hr
    rw [rawO_none]; iexact HR
  | some l =>
    unfold ownO
    iintro ⟨%σ, Hs, HG⟩
    have hG : rawO (GF := GF) (some l) σ ℓ ⊢@{T} SeatR l σ ℓ := by rw [rawO_some]; exact and_elim_r
    ihave HS := hG $$ HG
    imod (own_dnfSW (GF := GF) (σ := σ) (τ := τ) (ℓ := ℓ) (l := l)) $$ [Hs HS]
      with ⟨%σ₀, %r, %Zs, %Ds, %⟨hp, -, hu, hd⟩, #HD, HE, #Hle, #Hr, HS⟩
    · isplitl [Hs]; iexact Hs; iexact HS
    ihave HG := ((rawI_seated_celled (GF := GF) (σ := σ₀) (ℓ := ℓ) (l := l) (ℓ' := ℓ)).trans
      (and_mono_left (pure_mono fun h => ⟨h, rfl⟩)) : SeatR l σ₀ ℓ ⊢@{T} GuardR l σ₀ ℓ) $$ HS
    imodintro
    iexists σ₀, r, Zs, Ds
    isplit; ipureintro; exact ⟨hp, hu, hd⟩
    isplitl []; iexact HD
    isplitl [HE]; iexact HE
    isplitl []; iexact Hle
    isplitl []; iexact Hr
    rw [rawO_some]; iexact HG

omit [IslandsTokBind GF (LCode Loc K B)] [IslandsEx GF (LCode Loc K B) interpI] in
/-- A witness lender's key, under the switch (`RdrSwitch.hX`), and the way back; seated or not. -/
theorem rawO_showKey [RdrSwitch GF Loc Val K B interpI] {g : Option ℚ} {R : Share CAtom K B} :
    rawO g (.life .show a R) ℓ ⊢@{T} ∃ pk, IslandsI.Key a KMode.show ((R, ℓ) : LCode Loc K B) pk ∗
      (IslandsI.Key a KMode.show ((R, ℓ) : LCode Loc K B) pk -∗ rawO g (.life .show a R) ℓ) := by
  have hx := RdrSwitch.hX (GF := GF) (Val := Val) (interp := interpI) a R ℓ
  cases g with
  | none =>
    rw [rawO_none, hx]
    iintro ⟨%pk, HK⟩
    iexists pk
    isplitl [HK]; iexact HK
    iintro HK; iexists pk; iexact HK
  | some l =>
    rw [rawO_some]
    have hG : GuardR (GF := GF) l (.life .show a R) ℓ ⊢@{T}
        ⌜Islands2.Seat.SeatCodes.celled ((Share.life .show a R, ℓ) : LCode Loc K B) ∧
          Islands2.Seat.SeatCodes.seat ((Share.life .show a R, ℓ) : LCode Loc K B) = ℓ⌝ ∧ SeatR l (.life .show a R) ℓ := .rfl
    have hG' : iprop(⌜Islands2.Seat.SeatCodes.celled ((Share.life .show a R, ℓ) : LCode Loc K B) ∧
          Islands2.Seat.SeatCodes.seat ((Share.life .show a R, ℓ) : LCode Loc K B) = ℓ⌝ ∧ SeatR l (.life .show a R) ℓ)
        ⊢@{T} GuardR (GF := GF) l (.life .show a R) ℓ := .rfl
    have hin : rawI (GF := GF) (.life .show a R) ℓ ⊢@{T}
        ∃ pk, IslandsI.Key a KMode.show ((R, ℓ) : LCode Loc K B) pk ∗ (emp : T) := by
      rw [hx]; exact exists_mono fun _ => sep_emp.2
    have hout : ∀ pk, IslandsI.Key a KMode.show ((R, ℓ) : LCode Loc K B) pk ⊢@{T} rawI (GF := GF) (.life .show a R) ℓ :=
      fun pk => by rw [hx]; exact exists_intro (Ψ := fun p => IslandsI.Key a KMode.show ((R, ℓ) : LCode Loc K B) p) pk
    iintro H
    ihave ⟨%hc, HS⟩ := hG $$ H
    ihave ⟨%e, %l', %p', %⟨hhd, hev, hl⟩, HE, #Hl⟩ := seatR_ev (GF := GF) (σ := .life .show a R) (ℓ := ℓ) (l := l)
      (fun h => by cases h) $$ HS
    ihave HE := holdsE_mono (e := e) hin $$ HE
    ihave ⟨%pk, HE⟩ := holdsE_exists (GF := GF) (e := e) $$ HE
    ihave HE := holdsE_keyS (GF := GF) (e := e) (s := a) (c := (R, ℓ)) (p := pk) (Q := emp) $$ HE
    icases HE with (⟨%he, HK, -⟩ | ⟨HK, HE⟩)
    rotate_left
    · ihave %f := (holdsE_affine (GF := GF) (C := LCode Loc K B) (e := e) (P := (emp : T))) $$ HE
      exact f.elim
    subst he
    iexists pk
    isplitl [HK]; iexact HK
    iintro HK
    iapply hG'
    isplit; ipureintro; exact hc
    iapply (seatR_of_ev (GF := GF) (σ := .life .show a R) (ℓ := ℓ) (l := l) (l' := l')
      (e := .show a ((R, ℓ) : LCode Loc K B)) (p' := p') ⟨hhd, hev, hl⟩)
    isplitl [HK]
    · iapply (holdsE_mono (e := Islands2.End.show a ((R, ℓ) : LCode Loc K B)) (hout pk))
      iapply (holdsE_keyS1 (GF := GF) (s := a) (c := (R, ℓ))
        (p := pk)); iexact HK
    · iexact Hl

theorem lerF_lerR {ρ : Share CAtom K B} :
    lerF ((ρ, ℓ) : LCode Loc K B) (σ, ℓ) ⊢@{T} lerR (GF := GF) (Loc := Loc) u ρ σ := by
  unfold lerF lerR; exact fact_mono fun _ h _ => h.2

/-- The owner's witness is a lender at a live atom: C21 (i) = I-1 (`fz_rootK` at `RdI n`) + *root*, then the share
    at that atom. The twin of `own_showNode` (`SeenZAllLoc:145`). -/
theorem own_showNodeR [SeatReads GF (LCode Loc K B) Loc interpI] [IslandsIdx GF (LCode Loc K B) interpI]
    [IslandsFin GF (LCode Loc K B) interpI] [IslandsIdxW GF (LCode Loc K B) interpI]
    [RdrSwitch GF Loc Val K B interpI] {Bk : T} {g : Option ℚ} {ρ ρ' : Share CAtom K B} {Zs : SLog Loc K B}
    {Ds : List Atom} (hρ : Res (finOf Zs) (· ∈ Ds) (ρ, ℓ) ρ') :
    alive a.atom ∗ evLog Zs Ds ∗ lerF ((ρ', ℓ) : LCode Loc K B) (σ, ℓ) ∗ RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗
      rawO g (.life .show a ρ) ℓ ∗
      (RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗ rawO g (.life .show a ρ) ℓ -∗ upd (interp := interpI) Bk) ⊢@{T}
      upd (interp := interpI) (zSR Bk {a.atom} σ ℓ) := by
  iintro ⟨#Ha, #HE, #Hle, ⟨%n, HR⟩, HO, HW⟩
  ihave ⟨%pk, HK, HB⟩ := (rawO_showKey (Val := Val) (g := g) (a := a) (R := ρ) (ℓ := ℓ)) $$ HO
  have hr := look_root (GF := GF) (Val := Val) (n := n) (tol := true) (Kc := .rdI n) (s := a) (X := ρ) (ℓ := ℓ) (p := pk) rfl
  simp only [Cap.tok] at hr
  imod hr $$ [HR HK] with ⟨HR, HK, #Hc⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact HK
  ihave #Hc₀ := (certAtG_forget (interp := interpI) (tol := true) (n? := some n) (u := {a.atom}) (ℓ := ℓ) (r := ρ))
    $$ Hc
  ihave #HaD := (alive_aliveDR (GF := GF) (Loc := Loc) (K := K) (B := B) (a := a.atom)) $$ Ha
  have hc : aliveD {a.atom} ∗ evLog Zs Ds ∗ CertAtG (interp := interpI) true none {a.atom} ℓ ρ ⊢@{T}
      CertAtG (interp := interpI) true none {a.atom} ℓ ρ' := by
    rw [certAtG_eq0, certAtG_eq0]; exact cert0_res hρ
  ihave #Hc' := hc $$ [HaD HE Hc₀]
  · isplitl []; iexact HaD; isplitl []; iexact HE; iexact Hc₀
  have hD : CertAtG (interp := interpI) true none {a.atom} ℓ ρ' ∗ lerF ((ρ', ℓ) : LCode Loc K B) (σ, ℓ) ⊢@{T}
      RawI.shrD (GF := GF) σ {a.atom} ℓ := by
    rw [shrD_switch (Val := Val)]
    unfold shrDR
    iintro ⟨Hc, Hl⟩
    iexists ρ'
    isplitl [Hc]; iexact Hc
    iapply (lerF_lerR (GF := GF) (u := {a.atom}) (ρ := ρ') (σ := σ) (ℓ := ℓ)); iexact Hl
  imodintro
  iapply (zSR_start (Bk := Bk) (u := {a.atom}) (σ := σ) (ℓ := ℓ))
  isplitl []
  · iapply (alive_aliveDR (GF := GF) (Loc := Loc) (K := K) (B := B) (a := a.atom)); iexact Ha
  isplitl []
  · iapply hD; isplitl []; iexact Hc'; iexact Hle
  isplitl [HR]
  · iexists n; iexact HR
  iintro HRd
  iapply HW
  isplitl [HRd]; iexact HRd
  iapply HB; iexact HK

/-- What the owner's look opens to: the twin of `OpenO` (`SeenZAllLoc:248`) over `zSR` and `RdN`. -/
def OpenOR (Bk : T) (σ : Share CAtom K B) (ℓ : Loc) : T :=
  iprop((∃ a, zSR Bk {a} σ ℓ) ∨
    (∃ (w : World) (σ₀ r : Share CAtom K B) (g : Option ℚ) (Zs : SLog Loc K B) (Ds : List Atom),
      ⌜StopZ w r ∧ w ⊩ r ≤ʳ σ ∧ Res (finOf Zs) (· ∈ Ds) (σ₀, ℓ) r ∧ NoClaimTop σ₀ r ∧ ∀ m ∈ Ds, m ∈ w.dead⌝ ∧
      (now (· = w) ∗ evLog Zs Ds ∗ RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗ rawO g σ₀ ℓ ∗
        (RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗ ownO g r ℓ -∗ upd (interp := interpI) Bk))) ∨
    (∃ w : World, ⌜σ.hollow (Worlds.dead w) = true⌝ ∧ (now (· = w) ∗ True)))

/-- THE OWNER'S ACCESSOR over the new reader: the twin of `ownR_open` (`SeenZAllLoc:255`). -/
theorem ownRR_open [SeatReads GF (LCode Loc K B) Loc interpI] [IslandsIdx GF (LCode Loc K B) interpI]
    [IslandsFin GF (LCode Loc K B) interpI] [IslandsIdxW GF (LCode Loc K B) interpI]
    [RdrSwitch GF Loc Val K B interpI] {Bk : T} : ownRR Bk σ ℓ ⊢@{T} upd (interp := interpI) (OpenOR Bk σ ℓ) := by
  unfold ownRR
  iintro ⟨%ρ, %g, #Hb, HR, HO, HW⟩
  imod (own_whnfU (GF := GF) (g := g) (τ := ρ) (ℓ := ℓ)) $$ HO
    with ⟨%σ₀, %r, %Zs, %Ds, %⟨hp, hu, d, hd, hn⟩, #HDs, #HE, #Hle, #HWn, HX⟩
  ihave ⟨%w, %hW, #Hw⟩ := (whnfN_tag (GF := GF) (Loc := Loc) (σ := r)) $$ HWn
  ihave %hDs := (now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w)
    (ν := fun w : World => ∀ m ∈ Ds, m ∈ w.dead)) $$ [Hw HDs]
  · iframe Hw HDs
  ihave %hle := (leF_atw (GF := GF) (w := w) (c := ((r, ℓ) : LCode Loc K B)) (c' := (ρ, ℓ))) $$ [Hw Hle]
  · iframe Hw Hle
  ihave %hb' := (lerF_atw (GF := GF) (w := w) (c := ((ρ, ℓ) : LCode Loc K B)) (c' := (σ, ℓ))) $$ [Hw Hb]
  · iframe Hw Hb
  have hb : w ⊩ r ≤ʳ σ := leR_trans (leHf_leR hle.2) hb'.2
  have hnc : NoClaimTop σ₀ r := RawI.noClaimTop_of_dnf (fun e h => hd e h) hp hn hu
  have hback : leF ((r, ℓ) : LCode Loc K B) (ρ, ℓ) ∗
      (RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗ ownO g ρ ℓ -∗ upd (interp := interpI) Bk) ⊢@{T}
      (RdN (GF := GF) (Loc := Loc) (K := K) (B := B) ∗ ownO g r ℓ -∗ upd (interp := interpI) Bk) := by
    iintro ⟨#Hle, HW⟩ ⟨HR, HO⟩
    iapply HW
    isplitl [HR]; iexact HR
    iapply (ownO_sub (GF := GF) (g := g) (τ := r) (τ' := ρ) (ℓ := ℓ)); isplitl []; iexact Hle; iexact HO
  ihave HW := hback $$ [HW]
  · isplitl []; iexact Hle; iexact HW
  unfold OpenOR
  rcases whnf_casesU (GF := GF) (Loc := Loc) hW hb hu.2 hnc with ⟨a', X, X', rfl, rfl, ha, hX⟩ | hst | hF | hh
  · ihave #Ha := (alive_at (GF := GF) (Loc := Loc) (K := K) (B := B) ha) $$ Hw
    ihave #HXb := (lerF_atZ (GF := GF) (σ := X') (τ := σ) (x := ℓ) (show_leR_iff.1 hb)) $$ Hw
    ihave HZ := (own_showNodeR (Val := Val) (Bk := Bk) (g := g) (a := a') (ρ := X) (ρ' := X') (σ := σ) (ℓ := ℓ) hX)
      $$ [HR HX HW]
    · isplitl []; iexact Ha; isplitl []; iexact HE; isplitl []; iexact HXb; isplitl [HR]; iexact HR
      isplitl [HX]; iexact HX
      iintro ⟨HR, HX⟩
      iapply HW
      isplitl [HR]; iexact HR
      iapply (RawI.ownO_of_rawO_unf (GF := GF) (g := g) hu); isplitl []; iexact HE; iexact HX
    imod HZ
    imodintro
    ileft
    iexists a'.atom
    iexact HZ
  · imodintro
    iright; ileft
    iexists w, σ₀, r, g, Zs, Ds
    isplit
    · ipureintro; exact ⟨hst, hb, hu.2, hnc, hDs⟩
    · iframe Hw HE HR HX HW
  · ihave %f := ((rawO_rawI.trans (hF ℓ)).trans false_elim : _ ⊢@{T} ⌜False⌝) $$ HX
    exact f.elim
  · imodintro
    iright; iright
    iexists w
    isplit
    · ipureintro; exact hh
    · isplitl []; iexact Hw; itrivial

end Own

section Cell

variable [IslandsTokBind GF (LCode Loc K B)] [IslandsG GF (LCode Loc K B) interpI]
  [IslandsO GF (LCode Loc K B) interpI] [IslandsEx GF (LCode Loc K B) interpI]
  [SeatReads GF (LCode Loc K B) Loc interpI] [IslandsIdxTok GF (LCode Loc K B) interpI]
  [IslandsIdx GF (LCode Loc K B) interpI] [IslandsFin GF (LCode Loc K B) interpI]

attribute [local instance] IslandsIdxTok.fzN_persistent IslandsIdxTok.root_persistent IslandsG.fin_persistent

variable {u : Finset Atom} {ℓ : Loc} {b : B}

/-- SHR-STEP's tuple row with the node cell handed out ((NAV) + (NAV-T)). -/
theorem shrD_fieldCellR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {n : Nat} {τs : List (Share CAtom K B)} {i : Nat} (hi : i < τs.length) :
    aliveD u ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ RawI.shrD (GF := GF) (.tuple τs) u ℓ ⊢@{T}
    upd (interp := interpI) iprop(liftI (Mem.node ℓ τs.length) ∗ (liftI (Mem.node ℓ τs.length) -∗
      upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
        RawI.shrD (GF := GF) τs[i] u (Mem.field GF ℓ i)))) := by
  iintro ⟨#Ha, HR, #HD⟩
  imod (shrD_head (n := n) (U := .tuple τs) (u := u) (u' := u) (ℓ := ℓ)
    (fun _ _ => by simp [Share.hdR, Head.hollow])) $$ [Ha HR HD]
    with ⟨HR, %w, %Zs, %Ds, %z, %⟨hT, hok, hI, hD, -⟩, #Hw, #Hl, #Hc⟩
  · isplitl []; iexact Ha; isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
  rcases LookInv.shape_tuple (fun a h => hD a h) hok hI with h | ⟨σs, rfl⟩
  · exact absurd h hT
  obtain ⟨hlen, hf⟩ := LookInv.tuple hI
  have hi' : i < σs.length := hlen ▸ hi
  have h0 : CertAtRN (interp := interpI) n u ℓ (.tuple σs) ⊢@{T}
      CertAtRN (interp := interpI) n u (LocGeom.field ℓ i) σs[i] :=
    cert_part0 (tol := true) (D := fun _ => False) (π := [.fld i]) (SubP.fld hi' .here)
      (noOpenR (by intro h; cases h) (by intro h; cases h))
  ihave #Hc' := h0 $$ Hc
  ihave #HS' := (shrD_of_lookInv (n := n) (u := u) (hf i hi' hi)) $$ [Hw Ha Hl Hc']
  · isplitl []; iexact Hw; isplitl []; iexact Ha; isplitl []; iexact Hl; iexact Hc'
  ihave #HcT := (certAtG_plain (GF := GF) (Loc := Loc) (K := K) (B := B) (interp := interpI) (n? := some n) (u := u)
    (ℓ := ℓ) (r := .tuple σs)) $$ Hc
  imod (nav (GF := GF) (n := n) (u := u) (ℓ := ℓ) (r := .tuple σs)) $$ [HR Ha HcT]
    with ⟨%g, %r_c, %Zs₀, %Ds₀, %⟨hr, hn⟩, #Hl₀, HS, HW⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact HcT
  ihave ⟨%ρs_c, %-, Hn, Hb⟩ := (row_tuple (GF := GF) hr hn) $$ HS
  imodintro
  isplitl [Hn]
  · iapply (node_len (GF := GF) (Loc := Loc) (K := K) (B := B) (ℓ := ℓ) (n := σs.length) (m := τs.length) (by omega)); iexact Hn
  iintro Hn
  ihave HS := Hb $$ [Hn]
  · iapply (node_len (GF := GF) (Loc := Loc) (K := K) (B := B) (ℓ := ℓ) (n := τs.length) (m := σs.length) (by omega)); iexact Hn
  imod HW $$ HS with HR
  imodintro
  isplitl [HR]; iexact HR; iexact HS'

/-- SHR-STEP's constructor row with the tag cell handed out ((NAV) + (NAV-V)). -/
theorem shrD_cfieldCellR [RdrSwitch GF Loc Val K B interpI] [IslandsIdxHead GF (LCode Loc K B) interpI]
    {n k : Nat} {σs : List (Share CAtom K B)} {i : Nat} (hi : i < σs.length) :
    aliveD u ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ RawI.shrD (GF := GF) (.con b k σs) u ℓ ⊢@{T}
    upd (interp := interpI) iprop(liftI (Mem.cnode ℓ b k σs.length) ∗ (liftI (Mem.cnode ℓ b k σs.length) -∗
      upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗
        RawI.shrD (GF := GF) σs[i] u (Mem.cfield GF ℓ k i)))) := by
  iintro ⟨#Ha, HR, #HD⟩
  imod (shrD_head (n := n) (U := .con b k σs) (u := u) (u' := u) (ℓ := ℓ)
    (fun _ _ => by simp [Share.hdR, Head.hollow])) $$ [Ha HR HD]
    with ⟨HR, %w, %Zs, %Ds, %z, %⟨hT, hok, hI, hD, -⟩, #Hw, #Hl, #Hc⟩
  · isplitl []; iexact Ha; isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
  rcases LookInv.shape_con (fun a h => hD a h) hok hI with h | ⟨ρs, rfl⟩
  · exact absurd h hT
  obtain ⟨-, τs, hmem, hlen, hf⟩ := LookInv.con hI
  simp only [List.mem_singleton, Prod.mk.injEq] at hmem
  obtain ⟨-, rfl⟩ := hmem
  have hi' : i < ρs.length := hlen ▸ hi
  have h0 : CertAtRN (interp := interpI) n u ℓ (.variant b [(k, ρs)]) ⊢@{T}
      CertAtRN (interp := interpI) n u (LocGeom.cfield ℓ k i) ρs[i] :=
    cert_part0 (tol := true) (D := fun _ => False) (π := [.cfld i]) (SubP.cfld hi' .here)
      (noOpenR (by intro h; cases h) (by intro h; cases h))
  ihave #Hc' := h0 $$ Hc
  ihave #HS' := (shrD_of_lookInv (n := n) (u := u) (hf i hi' hi)) $$ [Hw Ha Hl Hc']
  · isplitl []; iexact Hw; isplitl []; iexact Ha; isplitl []; iexact Hl; iexact Hc'
  ihave #HcT := (certAtG_plain (GF := GF) (Loc := Loc) (K := K) (B := B) (interp := interpI) (n? := some n) (u := u)
    (ℓ := ℓ) (r := .variant b [(k, ρs)])) $$ Hc
  imod (nav (GF := GF) (n := n) (u := u) (ℓ := ℓ) (r := .variant b [(k, ρs)])) $$ [HR Ha HcT]
    with ⟨%g, %r_c, %Zs₀, %Ds₀, %⟨hr, hn⟩, #Hl₀, HS, HW⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact HcT
  ihave ⟨%m, %σs', %⟨hrc, -⟩, Hn, Hb⟩ := (row_variant (GF := GF) hr hn) $$ HS
  subst hrc
  obtain ⟨ρs', he, hl', -⟩ := ResF.inv_con hr
  simp only [Share.variant.injEq, List.cons.injEq, Prod.mk.injEq, and_true, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  imodintro
  isplitl [Hn]
  · iapply (cnode_len (GF := GF) (Loc := Loc) (K := K) (B := B) (ℓ := ℓ) (b := b) (n := σs'.length) (m := τs.length) (by omega)); iexact Hn
  iintro Hn
  ihave HS := Hb $$ [Hn]
  · iapply (cnode_len (GF := GF) (Loc := Loc) (K := K) (B := B) (ℓ := ℓ) (b := b) (n := τs.length) (m := σs'.length) (by omega)); iexact Hn
  imod HW $$ HS with HR
  imodintro
  isplitl [HR]; iexact HR; iexact HS'

theorem zSR_cellR {Bk : T} {σ τ : Share CAtom K B} {ℓ' : Loc} {X : T}
    (h : ∀ n, aliveD u ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ RawI.shrD (GF := GF) σ u ℓ ⊢@{T}
      upd (interp := interpI) iprop(X ∗ (X -∗ upd (interp := interpI)
        iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ RawI.shrD (GF := GF) τ u ℓ')))) :
    zSR Bk u σ ℓ ⊢@{T} upd (interp := interpI) iprop(X ∗ (X -∗ seenR Bk τ ℓ')) := by
  unfold zSR
  refine (IslandsG.upd_mono (interp := interpI) ?_).trans IslandsG.upd_trans
  iintro ⟨#Ha, #HD, ⟨%n, HR⟩, HW⟩
  imod (h n) $$ [Ha HR HD] with ⟨HX, HB⟩
  · isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
  imodintro
  isplitl [HX]; iexact HX
  iintro HX
  iapply (seenR_zS (Bk := Bk) (u := u) (σ := τ) (ℓ := ℓ'))
  unfold zSR
  imod HB $$ HX with ⟨HR, #HD'⟩
  imodintro
  isplitl []; iexact Ha
  isplitl []; iexact HD'
  isplitl [HR]
  · iexists n; iexact HR
  iexact HW

/-- `SeenZAllCellLoc:69`. -/
theorem rawI_con_split {n : Nat} {σs : List (Share CAtom K B)} :
    rawI (.variant b [(n, σs)]) ℓ ⊢@{T} liftI (Mem.cnode ℓ b n σs.length) ∗ rawsI σs (Mem.cfield GF ℓ n) 0 := by
  rw [rawI, rawAltsI]

variable [IslandsIdxW GF (LCode Loc K B) interpI] [RdrSwitch GF Loc Val K B interpI]

theorem ownRR_fieldR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} {τs : List (Share CAtom K B)} {i : Nat} (hi : i < τs.length) :
    ownRR Bk (.tuple τs) ℓ ⊢@{T} upd (interp := interpI) iprop(liftI (Mem.node ℓ τs.length) ∗
      (liftI (Mem.node ℓ τs.length) -∗ seenR Bk τs[i] (Mem.field GF ℓ i))) := by
  refine (ownRR_open (Val := Val)).trans ((IslandsG.upd_mono (interp := interpI) ?_).trans IslandsG.upd_trans)
  unfold OpenOR
  iintro (⟨%a, HZ⟩ | ⟨%w, %σ₀, %r, %g, %Zs, %Ds, %⟨hst, hb, hres, hnc, -⟩, #Hw, #HE, HR, HX, HW⟩ | ⟨%w, %hh, H⟩)
  · iapply (zSR_cellR (Bk := Bk) (u := {a}) (σ := .tuple τs) (ℓ := ℓ)
      (fun n => shrD_fieldCellR (Val := Val) (n := n) hi)); iexact HZ
  · obtain ⟨ρs, rfl, hf⟩ := stop_tuple hst hb
    obtain ⟨σs, rfl, hl, hc⟩ := res_tuple_of hres hnc
    have hi' : i < ρs.length := hf.length_eq ▸ hi
    have hiσ : i < σs.length := hl ▸ hi'
    have hlen : σs.length = τs.length := hl.symm.trans hf.length_eq
    ihave HX := (rawO_rawI (GF := GF) (g := g) (σ := .tuple σs) (ℓ := ℓ)) $$ HX
    rw [rawI_tuple]
    icases HX with ⟨Hn, HRs⟩
    have hs := rawsI_set (GF := GF) (f := Mem.field GF ℓ) (k := 0) hiσ
    simp only [Nat.zero_add] at hs
    ihave ⟨HY, HB⟩ := hs $$ HRs
    ihave #HL := (lerF_atZ (GF := GF) (σ := ρs[i]) (τ := τs[i]) (x := Mem.field GF ℓ i) (hf.get hi' hi)) $$ Hw
    imodintro
    isplitl [Hn]
    · iapply (node_len (GF := GF) (Loc := Loc) (K := K) (B := B) hlen); iexact Hn
    iintro Hn
    iapply (seenR_ownR (GF := GF) (Bk := Bk) (σ := τs[i]) (ℓ := Mem.field GF ℓ i))
    iapply (ownRR_mk (GF := GF) (ρ := ρs[i]) (g := none))
    isplitl []; iexact HL
    isplitl [HR]; iexact HR
    rw [ownO_none]
    isplitl [HY]
    · iapply (RawI.ownI_of_rawI_unf (GF := GF) (σ := σs[i]) (r := ρs[i]) (ℓ := Mem.field GF ℓ i)
        ⟨rfl, hc i hiσ hi'⟩); isplitl []; iexact HE; iexact HY
    iintro ⟨HR, HO⟩
    iapply HW
    isplitl [HR]; iexact HR
    iapply (RawI.tuple_closeOU (GF := GF) (g := g) (Zs := Zs) (Ds := Ds) hl hi' fun j h₁ h₂ _ => ⟨rfl, hc j h₁ h₂⟩)
    isplitl []; iexact HE
    isplitl [Hn]
    · iapply (node_len (GF := GF) (Loc := Loc) (K := K) (B := B) hlen.symm); iexact Hn
    iframe HB HO
  · simp [Share.hollow] at hh

/-- The twin of `seen_field` (`SeenI:47`); no premise beyond its own. -/
theorem seen_fieldR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} {τs : List (Share CAtom K B)} {i : Nat} (hi : i < τs.length) :
    seenR Bk (.tuple τs) ℓ ⊢@{T} upd (interp := interpI) iprop(liftI (Mem.node ℓ τs.length) ∗
      (liftI (Mem.node ℓ τs.length) -∗ seenR Bk τs[i] (Mem.field GF ℓ i))) :=
  seenR_elim' (ownRR_fieldR (Val := Val) hi)
    fun _ => zSR_cellR fun n => shrD_fieldCellR (Val := Val) (n := n) hi

theorem ownRR_cfieldR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} {σs : List (Share CAtom K B)} {n i : Nat} (hi : i < σs.length) :
    ownRR Bk (.con b n σs) ℓ ⊢@{T} upd (interp := interpI) iprop(liftI (Mem.cnode ℓ b n σs.length) ∗
      (liftI (Mem.cnode ℓ b n σs.length) -∗ seenR Bk σs[i] (Mem.cfield GF ℓ n i))) := by
  refine (ownRR_open (Val := Val)).trans ((IslandsG.upd_mono (interp := interpI) ?_).trans IslandsG.upd_trans)
  unfold OpenOR
  iintro (⟨%a, HZ⟩ | ⟨%w, %σ₀, %r, %g, %Zs, %Ds, %⟨hst, hb, hres, hnc, -⟩, #Hw, #HE, HR, HX, HW⟩ | ⟨%w, %hh, H⟩)
  · iapply (zSR_cellR (Bk := Bk) (u := {a}) (σ := .con b n σs) (ℓ := ℓ)
      (fun m => shrD_cfieldCellR (Val := Val) (n := m) hi)); iexact HZ
  · obtain ⟨n', ρs, τs, rfl, hm, hf⟩ := stop_variant hst hb
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨σs₀, rfl, hl, hc⟩ := res_con_of hres hnc
    have hi' : i < ρs.length := hf.length_eq ▸ hi
    have hiσ : i < σs₀.length := hl ▸ hi'
    have hlen : σs₀.length = τs.length := hl.symm.trans hf.length_eq
    ihave HX := (rawO_rawI (GF := GF) (g := g) (σ := .variant b [(n', σs₀)]) (ℓ := ℓ)) $$ HX
    ihave ⟨Hn, HRs⟩ := (rawI_con_split (GF := GF) (b := b) (n := n') (σs := σs₀) (ℓ := ℓ)) $$ HX
    have hs := rawsI_set (GF := GF) (f := Mem.cfield GF ℓ n') (k := 0) hiσ
    simp only [Nat.zero_add] at hs
    ihave ⟨HY, HB⟩ := hs $$ HRs
    ihave #HL := (lerF_atZ (GF := GF) (σ := ρs[i]) (τ := τs[i]) (x := Mem.cfield GF ℓ n' i) (hf.get hi' hi)) $$ Hw
    imodintro
    isplitl [Hn]
    · iapply (cnode_len (GF := GF) (Loc := Loc) (K := K) (B := B) hlen); iexact Hn
    iintro Hn
    iapply (seenR_ownR (GF := GF) (Bk := Bk) (σ := τs[i]) (ℓ := Mem.cfield GF ℓ n' i))
    iapply (ownRR_mk (GF := GF) (ρ := ρs[i]) (g := none))
    isplitl []; iexact HL
    isplitl [HR]; iexact HR
    rw [ownO_none]
    isplitl [HY]
    · iapply (RawI.ownI_of_rawI_unf (GF := GF) (σ := σs₀[i]) (r := ρs[i]) (ℓ := Mem.cfield GF ℓ n' i)
        ⟨rfl, hc i hiσ hi'⟩); isplitl []; iexact HE; iexact HY
    iintro ⟨HR, HO⟩
    iapply HW
    isplitl [HR]; iexact HR
    iapply (RawI.con_closeOU (GF := GF) (g := g) (b := b) (Zs := Zs) (Ds := Ds) hl hi' fun j h₁ h₂ _ => ⟨rfl, hc j h₁ h₂⟩)
    isplitl []; iexact HE
    isplitl [Hn]
    · iapply (cnode_len (GF := GF) (Loc := Loc) (K := K) (B := B) hlen.symm); iexact Hn
    iframe HB HO
  · simp [Share.hollow] at hh

/-- The twin of `seen_cfield` (`SeenI:52`); no premise beyond its own. -/
theorem seen_cfieldR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} {σs : List (Share CAtom K B)} {n i : Nat} (hi : i < σs.length) :
    seenR Bk (.con b n σs) ℓ ⊢@{T} upd (interp := interpI) iprop(liftI (Mem.cnode ℓ b n σs.length) ∗
      (liftI (Mem.cnode ℓ b n σs.length) -∗ seenR Bk σs[i] (Mem.cfield GF ℓ n i))) :=
  seenR_elim' (ownRR_cfieldR (Val := Val) hi)
    fun _ => zSR_cellR fun m => shrD_cfieldCellR (Val := Val) (n := m) hi

end Cell

section Ptr

variable [IslandsTokBind GF (LCode Loc K B)] [IslandsG GF (LCode Loc K B) interpI]
  [IslandsO GF (LCode Loc K B) interpI] [IslandsEx GF (LCode Loc K B) interpI]
  [SeatReads GF (LCode Loc K B) Loc interpI] [IslandsIdxTok GF (LCode Loc K B) interpI]
  [IslandsIdx GF (LCode Loc K B) interpI] [IslandsFin GF (LCode Loc K B) interpI]

variable {u : Finset Atom} {ℓ : Loc} {b : B}

theorem alive_aliveD_insert {a : Atom} : alive a ∗ aliveD u ⊢@{T} aliveD (insert a u) := by
  unfold alive aliveD
  refine sep_and.trans (now_and.2.trans (now_mono fun w h b hb => ?_))
  rcases Finset.mem_insert.1 hb with rfl | hb
  · exact h.1
  · exact h.2 b hb

/-- `zSR_cellR` with an existential cell, a persistent premise `Y` and a new deadline `u'`. -/
theorem zSR_cellExR {Bk : T} {σ : Share CAtom K B} {α : Type} {X : α → T} {τ : α → Share CAtom K B} {ℓ' : α → Loc}
    {Y : T} [Persistent Y] [Affine Y] {u' : Finset Atom} (hY : Y ∗ aliveD u ⊢@{T} aliveD u')
    (h : ∀ n, Y ∗ aliveD u ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ RawI.shrD (GF := GF) σ u ℓ ⊢@{T}
      upd (interp := interpI) iprop(∃ x, X x ∗ (X x -∗ upd (interp := interpI)
        iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ RawI.shrD (GF := GF) (τ x) u' (ℓ' x))))) :
    Y ∗ zSR Bk u σ ℓ ⊢@{T} upd (interp := interpI) iprop(∃ x, X x ∗ (X x -∗ seenR Bk (τ x) (ℓ' x))) := by
  unfold zSR
  refine sep_comm.1.trans (IslandsG.upd_frame_r.trans ((IslandsG.upd_mono (interp := interpI) ?_).trans IslandsG.upd_trans))
  iintro ⟨⟨#Ha, #HD, ⟨%n, HR⟩, HW⟩, #HY⟩
  ihave #Ha' := hY $$ [HY Ha]
  · isplitl []; iexact HY; iexact Ha
  imod (h n) $$ [HY Ha HR HD] with ⟨%x, HX, HB⟩
  · isplitl []; iexact HY; isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
  imodintro
  iexists x
  isplitl [HX]; iexact HX
  iintro HX
  iapply (seenR_zS (Bk := Bk) (u := u') (σ := τ x) (ℓ := ℓ' x))
  unfold zSR
  imod HB $$ HX with ⟨HR, #HD'⟩
  imodintro
  isplitl []; iexact Ha'
  isplitl []; iexact HD'
  isplitl [HR]
  · iexists n; iexact HR
  iexact HW

variable [IslandsIdxW GF (LCode Loc K B) interpI] [RdrSwitch GF Loc Val K B interpI]

theorem ownRR_ptr_boxR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} {τ : Share CAtom K B} (hk : Leaf.isRef (K := K) b = false) :
    ownRR Bk (.ptr b τ) ℓ ⊢@{T} upd (interp := interpI)
      iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' τ.layout) ∗ (liftI (Mem.ptr ℓ b ℓ' τ.layout) -∗ seenR Bk τ ℓ')) := by
  refine (ownRR_open (Val := Val)).trans ((IslandsG.upd_mono (interp := interpI) ?_).trans IslandsG.upd_trans)
  unfold OpenOR
  iintro (⟨%a, HZ⟩ | ⟨%w, %σ₀, %r, %g, %Zs, %Ds, %⟨hst, hb, hres, hnc, -⟩, #Hw, #HE, HR, HX, HW⟩ | ⟨%w, %hh, H⟩)
  · have hz : emp ∗ zSR Bk {a} (.ptr b τ) ℓ ⊢@{T} upd (interp := interpI)
        iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' τ.layout) ∗ (liftI (Mem.ptr ℓ b ℓ' τ.layout) -∗ seenR Bk τ ℓ')) :=
      zSR_cellExR (Y := emp) (X := fun ℓ' => liftI (Mem.ptr ℓ b ℓ' τ.layout)) (τ := fun _ => τ) (ℓ' := id)
        sep_elim_right (fun n => sep_elim_right.trans (shrD_boxR (Val := Val) (n := n) hk))
    iapply hz
    isplitl []; iempintro; iexact HZ
  · obtain ⟨X', rfl, hX, hlay⟩ := stop_ptr (.inl hk) hst hb
    obtain ⟨X₁, rfl⟩ := ResF.head_ptrG hres hnc
    ihave HX := (rawO_rawI (GF := GF) (g := g) (σ := .ptr b X₁) (ℓ := ℓ)) $$ HX
    rw [rawI_ptr]
    icases HX with ⟨%ℓ', Hp, Htk, %hpin, HY⟩
    obtain ⟨X'', e, hX₁, hpX⟩ := ResF.ptr_child (ℓ' := ℓ') hpin.1 hres
    cases e
    have hlay₁ : X₁.layout = τ.layout := (ResF.layout hX₁).trans hlay
    ihave #HL := (lerF_atZ (GF := GF) (σ := X') (τ := τ) (x := ℓ') hX) $$ Hw
    imodintro
    iexists ℓ'
    isplitl [Hp]
    · iapply (ptr_lay (GF := GF) (Loc := Loc) (K := K) (B := B) hlay₁); iexact Hp
    iintro Hp
    iapply (seenR_ownR (GF := GF) (Bk := Bk) (σ := τ) (ℓ := ℓ'))
    iapply (ownRR_mk (GF := GF) (ρ := X') (g := none))
    isplitl []; iexact HL
    isplitl [HR]; iexact HR
    rw [ownO_none]
    isplitl [HY]
    · iapply (RawI.ownI_of_rawI_unf (GF := GF) (σ := X₁) (r := X') (ℓ := ℓ') ⟨rfl, hX₁⟩)
      isplitl []; iexact HE; iexact HY
    iintro ⟨HR, HO⟩
    iapply HW
    isplitl [HR]; iexact HR
    iapply (ptr_closeO (GF := GF) (g := g) (σ' := X') (b := b) (ℓ := ℓ) (ℓ' := ℓ')
      (fun x h => Option.some.inj (hpin.1.symm.trans (hpX.symm.trans h))))
    isplitl [Hp]
    · iapply (ptr_lay (GF := GF) (Loc := Loc) (K := K) (B := B) hlay.symm); iexact Hp
    isplitl [Htk]; iexact Htk
    rw [hk]
    iapply (ownP_false (GF := GF) (τ := X') (ℓ := ℓ')); iexact HO
  · simp [Share.hollow, hk] at hh

/-- The twin of `seen_ptr_box` (`SeenI:76`); no premise beyond its own. -/
theorem seen_ptr_boxR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} {τ : Share CAtom K B} (hk : Leaf.isRef (K := K) b = false) :
    seenR Bk (.ptr b τ) ℓ ⊢@{T} upd (interp := interpI)
      iprop(∃ ℓ', liftI (Mem.ptr ℓ b ℓ' τ.layout) ∗ (liftI (Mem.ptr ℓ b ℓ' τ.layout) -∗ seenR Bk τ ℓ')) :=
  seenR_elim' (ownRR_ptr_boxR (Val := Val) hk) fun u =>
    emp_sep.2.trans (zSR_cellExR (u := u) (u' := u) (Y := emp) (X := fun ℓ' => liftI (Mem.ptr ℓ b ℓ' τ.layout))
      (τ := fun _ => τ) (ℓ' := id) sep_elim_right
      (fun n => sep_elim_right.trans (shrD_boxR (Val := Val) (n := n) hk)))

/-- `SeenZAllCellLoc:241`: open the key of a live edit node the owner holds: the content guarded at the island's level, and the way back. -/
theorem edit_openR [IslandsOpenTriv GF (LCode Loc K B) interpI] {g : Option ℚ} {C₀ P₀ κ : Share CAtom K B} {e : CAtom} :
    openable e.atom ∗ rawO g (.life (.edit C₀ P₀) e κ) ℓ ⊢@{T}
      upd iprop(∃ l : ℚ, GuardR l C₀ ℓ ∗ ∀ σ', GuardR l σ' ℓ -∗
        upd (rawO g (.life (.edit σ' P₀) e κ) ℓ)) := by
  cases g with
  | none =>
    rw [rawO_none]
    iintro ⟨#Ha, HR⟩
    imod (rawI_edit_split (GF := GF) (C := C₀) (P := P₀) (a := e) (ℓ := ℓ) (σ₁ := κ) (L := κ.layout) rfl) $$ [HR]
      with ⟨%l, ⟨#HL, HK, #Hl⟩, HBk⟩
    · isplitl []; iexact Ha; iexact HR
    imod (deref_rawS (GF := GF) (a := e) (C := C₀) (P := P₀) (L := κ.layout) (ℓ := ℓ) (l := l)) $$ [HK]
      with ⟨HH, HG⟩
    · isplitl []; iexact Ha; iframe HL HK Hl
    imodintro
    iexists l
    iframe HG
    iintro %σ' HG'
    imod (reref_rawS (GF := GF) (C' := σ') (a := e) (C := C₀) (P := P₀) (L := κ.layout) (ℓ := ℓ) (l := l)) $$ [HH HG']
      with ⟨#HL', HK', #Hl'⟩
    · isplitl [HH]; iexact HH; iexact HG'
    ihave HK := HBk $$ %σ' HL' HK' Hl'
    imod HK
    imodintro
    rw [rawO_none]; iexact HK
  | some l' =>
    rw [rawO_some]
    have hG : GuardR (GF := GF) l' (.life (.edit C₀ P₀) e κ) ℓ ⊢@{T} SeatR l' (.life (.edit C₀ P₀) e κ) ℓ := and_elim_r
    iintro ⟨#Ha, HG⟩
    ihave HS := hG $$ HG
    imod (seatR_edit_split (GF := GF) (l := l') (C := C₀) (P := P₀) (σ₁ := κ) (a := e) (ℓ := ℓ) (L := κ.layout) rfl)
      $$ [HS] with ⟨%l, ⟨#HL, HK, #Hl⟩, HBk⟩
    · isplitl []; iexact Ha; iexact HS
    imod (deref_rawS (GF := GF) (a := e) (C := C₀) (P := P₀) (L := κ.layout) (ℓ := ℓ) (l := l)) $$ [HK]
      with ⟨HH, HG⟩
    · isplitl []; iexact Ha; iframe HL HK Hl
    imodintro
    iexists l
    iframe HG
    iintro %σ' HG'
    imod (reref_rawS (GF := GF) (C' := σ') (a := e) (C := C₀) (P := P₀) (L := κ.layout) (ℓ := ℓ) (l := l)) $$ [HH HG']
      with ⟨#HL', HK', #Hl'⟩
    · isplitl [HH]; iexact HH; iexact HG'
    ihave HK := HBk $$ %σ' HL' HK' Hl'
    imod HK
    imodintro
    rw [rawO_some]
    unfold GuardR GuardC
    isplit
    · ipureintro; exact ⟨⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩, rfl⟩
    · iexact HK

theorem zSR_stepR {Bk : T} {σ τ : Share CAtom K B} {ℓ' : Loc} {Y : T} [Persistent Y] [Affine Y] {u' : Finset Atom}
    (hY : Y ∗ aliveD u ⊢@{T} aliveD u')
    (h : ∀ n, Y ∗ aliveD u ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ RawI.shrD (GF := GF) σ u ℓ ⊢@{T}
      upd (interp := interpI) iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ RawI.shrD (GF := GF) τ u' ℓ')) :
    Y ∗ zSR Bk u σ ℓ ⊢@{T} upd (interp := interpI) (seenR Bk τ ℓ') := by
  have h' : ∀ n, Y ∗ aliveD u ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ RawI.shrD (GF := GF) σ u ℓ ⊢@{T}
      upd (interp := interpI) iprop(∃ _x : Unit, (emp : T) ∗ ((emp : T) -∗ upd (interp := interpI)
        iprop(IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ RawI.shrD (GF := GF) τ u' ℓ'))) := fun n => by
    iintro H
    imod (h n) $$ H with HP
    imodintro
    iexists ()
    isplitl []; iempintro
    iintro -
    imodintro; iexact HP
  refine (zSR_cellExR (X := fun _ => (emp : T)) (τ := fun _ => τ) (ℓ' := fun _ => ℓ') hY h').trans
    (IslandsG.upd_mono (interp := interpI) ?_)
  iintro ⟨%_, -, HW⟩
  iapply HW; iempintro

theorem ownRR_ownerR [IslandsIdxHead GF (LCode Loc K B) interpI] [IslandsOpenTriv GF (LCode Loc K B) interpI]
    {Bk : T} {C P σ : Share CAtom K B} {a : CAtom} :
    openable a.atom ∗ ownRR Bk (.life (.edit C P) a σ) ℓ ⊢@{T} upd (interp := interpI) (seenR Bk C ℓ) := by
  iintro ⟨#Ha, HO⟩
  imod (ownRR_open (Val := Val) (Bk := Bk) (σ := .life (.edit C P) a σ) (ℓ := ℓ)) $$ HO with HO
  unfold OpenOR
  icases HO with
    (⟨%a', HZ⟩ | ⟨%w, %σ₀, %r, %g, %Zs, %Ds, %⟨hst, hb, hres, hnc, hDs⟩, #Hw, #HE, HR, HX, HW⟩ | ⟨%w, %hh, #Hw, H⟩)
  · iapply (zSR_stepR (Bk := Bk) (u := {a'}) (u' := insert a.atom {a'}) (σ := .life (.edit C P) a σ) (τ := C)
      (ℓ := ℓ) (ℓ' := ℓ) (Y := openable a.atom) ((sep_mono_left openable_alive).trans alive_aliveD_insert)
      (fun n => (sep_mono_left openable_alive).trans (shrD_ownerR (Val := Val) (n := n))))
    iframe Ha HZ
  · ihave %⟨hm, hmh⟩ := (now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w)
        (ν := fun v : World => a.atom ∉ v.dead ∧ a.atom ∉ v.hid)) $$ [Hw Ha]
    · isplitl []; iexact Hw; unfold openable; iexact Ha
    obtain ⟨C₀, P₀, e, κ, rfl, he, hC, hdom⟩ := stop_edit hm hst hb
    have heh : e.atom ∉ w.hid := not_hid_of_dead_imp hm hmh hdom
    obtain ⟨C₁, rfl, hC₁⟩ := ResF.head_edit hres hnc (fun h => he (hDs _ h))
    ihave #He := (openable_at (GF := GF) (Loc := Loc) (K := K) (B := B) he heh) $$ Hw
    imod (edit_openR (GF := GF) (g := g) (C₀ := C₁) (P₀ := P₀) (κ := κ) (e := e) (ℓ := ℓ)) $$ [HX] with ⟨%l, HG, HB⟩
    · isplitl []; iexact He; iexact HX
    ihave #HL := (lerF_atZ (GF := GF) (σ := C₀) (τ := C) (x := ℓ) hC) $$ Hw
    imodintro
    iapply (seenR_ownR (GF := GF) (Bk := Bk) (σ := C) (ℓ := ℓ))
    iapply (ownRR_mk (GF := GF) (ρ := C₀) (g := some l))
    isplitl []; iexact HL
    isplitl [HR]; iexact HR
    rw [ownO_some]
    isplitl [HG]
    · iapply (RawI.ownG_of_guardR_unf (GF := GF) (σ := C₁) (r := C₀) (ℓ := ℓ) (l := l) ⟨rfl, hC₁⟩)
      isplitl []; iexact HE; iexact HG
    iintro ⟨HR, HO⟩
    unfold ownG
    icases HO with ⟨%σ', Hσ', HG'⟩
    ihave HK := HB $$ %σ' HG'
    imod HK
    iapply HW
    isplitl [HR]; iexact HR
    unfold ownO
    iexists .life (.edit σ' P₀) e κ
    isplitl [Hσ']
    · iapply (satF_edit_content (GF := GF) (σ := σ') (C := C₀) (P := P₀) (a := e) (τ := κ) (ℓ := ℓ)); iexact Hσ'
    iexact HK
  · ihave %⟨hm, -⟩ := (now_at (GF := GF) (Loc := Loc) (K := K) (B := B) (w := w)
        (ν := fun v : World => a.atom ∉ v.dead ∧ a.atom ∉ v.hid)) $$ [Hw Ha]
    · isplitl []; iexact Hw; unfold openable; iexact Ha
    exfalso
    have h := edit_hollow (K := K) (C := C) (P := P) (σ := σ) hm
    rw [Share.hollow_hdR] at h
    rw [h] at hh
    cases hh

/-- The twin of `seen_owner` (`SeenI:73`); no premise beyond its own. -/
theorem seen_ownerR [IslandsIdxHead GF (LCode Loc K B) interpI] [IslandsOpenTriv GF (LCode Loc K B) interpI]
    {Bk : T} {C P σ : Share CAtom K B} {a : CAtom} :
    openable a.atom ∗ seenR Bk (.life (.edit C P) a σ) ℓ ⊢@{T} upd (interp := interpI) (seenR Bk C ℓ) :=
  seenR_elim (ownRR_ownerR (Val := Val)) fun u =>
    zSR_stepR (u := u) (u' := insert a.atom u) (Y := openable a.atom)
      ((sep_mono_left openable_alive).trans alive_aliveD_insert)
      (fun n => (sep_mono_left openable_alive).trans (shrD_ownerR (Val := Val) (n := n)))

/-- `LookPureLoc:356`. -/
theorem inert_not_matchL {w : World} {h h' : Head CAtom K B} (hi : Head.Inert h) (hh : h'.hollow (Worlds.dead w) = false)
    (hk : (∃ σs, h' = .tuple σs) ∨ (∃ b alts, h' = .variant b alts) ∨ (∃ b τ, h' = .ptr b τ) ∨
      (∃ C P a κ L₁, h' = .edit C P a κ L₁) ∨ ∃ L₁, h' = .absurd L₁)
    (m : h.MatchR LeR w h') : False := by
  rcases m with ⟨m, -⟩ | m
  · rw [hh] at m; cases m
  · rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    rcases hk with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
    simp [Head.MatchS, Head.isAbsurd] at m

/-- SHAPE at a variant of any alternatives (`LookInv.shape_con`, `LookPureLoc:384`, for a list of alternatives). -/
theorem LookInv.shape_variantL {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop} {w : World}
    (hD : ∀ a, D a → a ∈ w.dead) {σ : Share CAtom K B} {alts : List (Nat × List (Share CAtom K B))}
    (hne : alts ≠ []) (hok : NodeOk w σ) (h : LookInv L D w (σ, ℓ) (.variant b alts)) :
    Transp w σ ∨ ∃ k σs, σ = .variant b [(k, σs)] := by
  obtain ⟨a₀, alts, rfl⟩ : ∃ a₀ alts', alts = a₀ :: alts' := by
    cases alts with
    | nil => exact absurd rfl hne
    | cons a₀ alts' => exact ⟨a₀, alts', rfl⟩
  by_cases hT : Transp w σ
  · exact .inl hT
  have h' := h
  obtain ⟨R, hR, hle⟩ := h
  have m := leR_iff.1 hle w le_rfl
  simp only [Share.hdR] at m
  have hk : ∃ b' alts', (Head.variant b (a₀ :: alts) : Head CAtom K B) = .variant b' alts' := ⟨_, _, rfl⟩
  rcases res_hdR_cases hD hok hT hR with ⟨_, _, -, e⟩ | ⟨b', n', σs, _, rfl, -⟩ | ⟨_, _, _, _, -, e⟩ |
    ⟨_, _, _, _, _, _, -, -, -, e⟩ | hi
  · rw [e] at m; rcases m with ⟨m, -⟩ | m <;> simp [Head.hollow, Head.MatchS] at m
  · obtain ⟨rfl, -⟩ := LookInv.con h'
    exact .inr ⟨n', σs, rfl⟩
  all_goals first
    | (rw [e] at m; rcases m with ⟨m, -⟩ | m <;> simp [Head.hollow, Head.MatchS] at m)
    | exact (inert_not_matchL hi rfl (.inr (.inl hk)) m).elim

/-- SHR-STEP's tag row: one alternative of the bound, its tag cell handed out ((NAV) + (NAV-V)). -/
theorem shrD_tagCellR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {n : Nat} {alts : List (Nat × List (Share CAtom K B))} (hne : alts ≠ []) :
    aliveD u ∗ IslandsIdxTok.RdI (GF := GF) (interp := interpI) n ∗ RawI.shrD (GF := GF) (.variant b alts) u ℓ ⊢@{T}
    upd (interp := interpI) iprop(∃ k τs, ⌜(k, τs) ∈ alts⌝ ∧ (liftI (Mem.cnode ℓ b k τs.length) ∗
      (liftI (Mem.cnode ℓ b k τs.length) -∗ upd (interp := interpI) (IslandsIdxTok.RdI (GF := GF) (interp := interpI) n)))) := by
  obtain ⟨a₀, alts', rfl⟩ : ∃ a₀ alts', alts = a₀ :: alts' := by
    cases alts with
    | nil => exact absurd rfl hne
    | cons a₀ alts' => exact ⟨a₀, alts', rfl⟩
  iintro ⟨#Ha, HR, #HD⟩
  imod (shrD_head (n := n) (U := .variant b (a₀ :: alts')) (u := u) (u' := u) (ℓ := ℓ)
    (fun _ _ => by simp [Share.hdR, Head.hollow])) $$ [Ha HR HD]
    with ⟨HR, %w, %Zs, %Ds, %z, %⟨hT, hok, hI, hD, -⟩, #Hw, #Hl, #Hc⟩
  · isplitl []; iexact Ha; isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
  rcases LookInv.shape_variantL (fun a h => hD a h) (List.cons_ne_nil _ _) hok hI with h | ⟨k, ρs, rfl⟩
  · exact absurd h hT
  obtain ⟨-, τs, hmem, hlen, -⟩ := LookInv.con hI
  ihave #HcT := (certAtG_plain (GF := GF) (Loc := Loc) (K := K) (B := B) (interp := interpI) (n? := some n) (u := u)
    (ℓ := ℓ) (r := .variant b [(k, ρs)])) $$ Hc
  imod (nav (GF := GF) (n := n) (u := u) (ℓ := ℓ) (r := .variant b [(k, ρs)])) $$ [HR Ha HcT]
    with ⟨%g, %r_c, %Zs₀, %Ds₀, %⟨hr, hn⟩, #Hl₀, HS, HW⟩
  · isplitl [HR]; iexact HR; isplitl []; iexact Ha; iexact HcT
  ihave ⟨%m, %σs', %⟨hrc, -⟩, Hn, Hb⟩ := (row_variant (GF := GF) hr hn) $$ HS
  subst hrc
  obtain ⟨ρs', he, hl', -⟩ := ResF.inv_con hr
  simp only [Share.variant.injEq, List.cons.injEq, Prod.mk.injEq, _root_.and_true, _root_.true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  imodintro
  iexists k, τs
  isplit
  · ipureintro; exact hmem
  isplitl [Hn]
  · iapply (cnode_len (GF := GF) (Loc := Loc) (K := K) (B := B) (ℓ := ℓ) (b := b) (n := σs'.length) (m := τs.length)
      (by omega)); iexact Hn
  iintro Hn
  ihave HS := Hb $$ [Hn]
  · iapply (cnode_len (GF := GF) (Loc := Loc) (K := K) (B := B) (ℓ := ℓ) (b := b) (n := τs.length) (m := σs'.length)
      (by omega)); iexact Hn
  iapply HW; iexact HS

theorem zSR_tagR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} {alts : List (Nat × List (Share CAtom K B))} (hne : alts ≠ []) :
    zSR Bk u (.variant b alts) ℓ ⊢@{T} upd (interp := interpI) iprop(∃ n τs, ⌜(n, τs) ∈ alts⌝ ∧
      (liftI (Mem.cnode ℓ b n τs.length) ∗ (liftI (Mem.cnode ℓ b n τs.length) -∗ seenR Bk (.variant b alts) ℓ))) := by
  unfold zSR
  refine (IslandsG.upd_mono (interp := interpI) ?_).trans IslandsG.upd_trans
  iintro ⟨#Ha, #HD, ⟨%n, HR⟩, HW⟩
  imod (shrD_tagCellR (Val := Val) (n := n) (b := b) (alts := alts) (u := u) (ℓ := ℓ) hne) $$ [Ha HR HD]
    with ⟨%k, %τs, %hm, Hn, HB⟩
  · isplitl []; iexact Ha; isplitl [HR]; iexact HR; iexact HD
  imodintro
  iexists k, τs
  isplit
  · ipureintro; exact hm
  isplitl [Hn]; iexact Hn
  iintro Hn
  iapply (seenR_zS (Bk := Bk) (u := u) (σ := .variant b alts) (ℓ := ℓ))
  unfold zSR
  imod HB $$ Hn with HR
  imodintro
  isplitl []; iexact Ha
  isplitl []; iexact HD
  isplitl [HR]
  · iexists n; iexact HR
  iexact HW

theorem ownRR_tagR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} {alts : List (Nat × List (Share CAtom K B))} (hne : alts ≠ []) :
    ownRR Bk (.variant b alts) ℓ ⊢@{T} upd (interp := interpI) iprop(∃ n τs, ⌜(n, τs) ∈ alts⌝ ∧
      (liftI (Mem.cnode ℓ b n τs.length) ∗ (liftI (Mem.cnode ℓ b n τs.length) -∗ seenR Bk (.variant b alts) ℓ))) := by
  refine (ownRR_open (Val := Val)).trans ((IslandsG.upd_mono (interp := interpI) ?_).trans IslandsG.upd_trans)
  unfold OpenOR
  iintro (⟨%a, HZ⟩ | ⟨%w, %σ₀, %r, %g, %Zs, %Ds, %⟨hst, hb, hres, hnc, -⟩, #Hw, #HE, HR, HX, HW⟩ | ⟨%w, %hh, H⟩)
  · iapply (zSR_tagR (Val := Val) (Bk := Bk) (u := {a}) (b := b) (alts := alts) (ℓ := ℓ) hne); iexact HZ
  · obtain ⟨n, ρs, τs, rfl, hm, hf⟩ := stop_variant hst hb
    obtain ⟨σs, rfl, hl, -⟩ := res_con_of hres hnc
    have hlen : σs.length = τs.length := hl.symm.trans hf.length_eq
    ihave HX := (rawO_rawI (GF := GF) (g := g) (σ := .variant b [(n, σs)]) (ℓ := ℓ)) $$ HX
    ihave ⟨Hn, HQ⟩ := (rawI_con_expose (GF := GF) (b := b) (σs := σs) (n := n) (ℓ := ℓ)) $$ HX
    ihave #HL := (lerF_atZ (GF := GF) (σ := .variant b [(n, ρs)]) (τ := .variant b alts) (x := ℓ) hb) $$ Hw
    imodintro
    iexists n, τs
    isplit
    · ipureintro; exact hm
    isplitl [Hn]
    · iapply (cnode_len (GF := GF) (Loc := Loc) (K := K) (B := B) hlen); iexact Hn
    iintro Hn
    ihave HX := HQ $$ [Hn]
    · iapply (cnode_len (GF := GF) (Loc := Loc) (K := K) (B := B) hlen.symm); iexact Hn
    iapply (seenR_ownR (GF := GF) (Bk := Bk) (σ := .variant b alts) (ℓ := ℓ))
    iapply (ownRR_mk (GF := GF) (ρ := .variant b [(n, ρs)]) (g := g))
    isplitl []; iexact HL
    isplitl [HR]; iexact HR
    isplitl [HX]
    · iapply (RawI.ownO_of_rawO_unf (GF := GF) (g := g) (σ := .variant b [(n, σs)]) (r := .variant b [(n, ρs)])
        (ℓ := ℓ) ⟨rfl, hres⟩)
      isplitl []; iexact HE
      iapply (rawO_cell (GF := GF) (g := g) (σ := .variant b [(n, σs)]) (ℓ := ℓ) (.variant _ _ _)); iexact HX
    iexact HW
  · simp [Share.hollow] at hh

/-- The twin of `seen_tag` (`SeenI:57`) for a non-empty list of alternatives; no premise beyond its own. -/
theorem seen_tagR [IslandsIdxHead GF (LCode Loc K B) interpI]
    {Bk : T} {alts : List (Nat × List (Share CAtom K B))} (hne : alts ≠ []) :
    seenR Bk (.variant b alts) ℓ ⊢@{T} upd (interp := interpI) iprop(∃ n τs, ⌜(n, τs) ∈ alts⌝ ∧
      (liftI (Mem.cnode ℓ b n τs.length) ∗ (liftI (Mem.cnode ℓ b n τs.length) -∗ seenR Bk (.variant b alts) ℓ))) :=
  seenR_elim' (ownRR_tagR (Val := Val) hne) fun _ => zSR_tagR (Val := Val) hne

end Ptr

end BorrowCheck.BL.ResCore
