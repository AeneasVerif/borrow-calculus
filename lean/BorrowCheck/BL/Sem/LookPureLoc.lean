module

public import BorrowCheck.BL.Sem.ResCoreUpLoc
public import BorrowCheck.BL.Sem.ReadNodePureLoc

@[expose] public noncomputable section

/-! L4, located: the look's invariant `LookInv` over the core's unfolding `ResCore.Res` and its rows (`core-r8.md`
    §4.2 – 4.3): pin, lender (the witness's, hidden from the reader), the bound's lender and dead loan, a dead claim
    unfolded by the log, a dead edit node, tuple, constructor, pointer, key, owner (`own`), read node (`rd`); FACE-C at a
    live owner, and the stored node under an unfolded one by RES-HEAD (i) – (v). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Iris
open Worlds (dead dead_mono)

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

/-- A stored code is below `τ` at the owner's order after some unfolding through the log. -/
def SatH (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) (w : World) (c : Share CAtom K B × Loc)
    (τ : Share CAtom K B) : Prop :=
  ∃ R, Res L D c R ∧ w ⊩ R ≤ₕ τ

/-- LOOK-INV: some unfolding of the stored code `c` is read-below the bound `U`. -/
def LookInv (L : Slot → (Share CAtom K B × Loc) → Prop) (D : Atom → Prop) (w : World) (c : Share CAtom K B × Loc)
    (U : Share CAtom K B) : Prop :=
  ∃ R, Res L D c R ∧ w ⊩ R ≤ʳ U

section Rows

variable {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

theorem dead_of_D (hD : ∀ a, D a → a ∈ w.dead) {e : Slot} (h : D e.atom) : dead w e = true :=
  World.dead_iff.2 (hD _ h)

theorem SatH.lookInv {c : Share CAtom K B × Loc} {U : Share CAtom K B} (h : SatH L D w c U) : LookInv L D w c U :=
  let ⟨R, hR, hle⟩ := h
  ⟨R, hR, leHf_leR hle⟩

theorem LookInv.of_res {c : Share CAtom K B × Loc} {R₁ U : Share CAtom K B} (h₁ : Res L D c R₁)
    (h : LookInv L D w (R₁, c.2) U) : LookInv L D w c U :=
  let ⟨R, hR, hle⟩ := h
  ⟨R, ResF.trans h₁ hR, hle⟩

theorem LookInv.show_right_iff {c : Share CAtom K B × Loc} {a : Slot} {U : Share CAtom K B} :
    LookInv L D w c (.life .show a U) ↔ LookInv L D w c U :=
  ⟨fun ⟨R, hR, hle⟩ => ⟨R, hR, leR_show_iff.1 hle⟩, fun ⟨R, hR, hle⟩ => ⟨R, hR, leR_show_iff.2 hle⟩⟩

theorem LookInv.dead_right_iff {c : Share CAtom K B × Loc} {π : Access CAtom K B} {a : Slot} {U : Share CAtom K B}
    (ha : dead w a = true) : LookInv L D w c (.life π a U) ↔ LookInv L D w c U :=
  ⟨fun ⟨R, hR, hle⟩ => ⟨R, hR, (leR_dead_right_iff ha).1 hle⟩,
   fun ⟨R, hR, hle⟩ => ⟨R, hR, (leR_dead_right_iff ha).2 hle⟩⟩

theorem LookInv.pin {σ U : Share CAtom K B} {y : Nat} {ℓ : Loc}
    (h : LookInv L D w (.pin y σ, ℓ) U) : LookInv L D w (σ, ℓ) U := by
  obtain ⟨R, hR, hle⟩ := h
  obtain ⟨ρ, rfl, h'⟩ := ResF.inv_pin hR
  exact ⟨ρ, h', pin_leR_iff.1 hle⟩

/-- A lender of the witness, alive or dead: the reader does not see it. -/
theorem LookInv.lend {X U : Share CAtom K B} {s : Slot} {ℓ : Loc}
    (h : LookInv L D w (.life .show s X, ℓ) U) : LookInv L D w (X, ℓ) U := by
  obtain ⟨R, hR, hle⟩ := h
  obtain ⟨ρ, rfl, h'⟩ := ResF.inv_show hR
  exact ⟨ρ, h', show_leR_iff.1 hle⟩

/-- A dead claim, unfolded by the log at the island's entry `c'` whose unfolding is below the promise. -/
theorem LookInv.claim (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂) {t : Slot} {P U : Share CAtom K B}
    {c' : Share CAtom K B × Loc} {ℓ : Loc} (ht : dead w t = true) (hc : L t c')
    (hdel : LookInv L D w c' P) (h : LookInv L D w (.life .none t P, ℓ) U) : LookInv L D w c' U := by
  obtain ⟨R, hR, hle⟩ := h
  rcases ResF.inv_none hR with rfl | ⟨c'', _, hc'', _, _, _, h'⟩
  · obtain ⟨R₀, h₀, hle₀⟩ := hdel
    exact ⟨R₀, h₀, leR_trans hle₀ ((leR_dead_left_iff ht).1 hle)⟩
  · obtain rfl := hfun _ _ _ hc'' hc
    exact ⟨R, h', hle⟩

/-- A dead edit node: its continuation. -/
theorem LookInv.cont {C P σ U : Share CAtom K B} {e : Slot} {ℓ : Loc} (he : dead w e = true)
    (h : LookInv L D w (.life (.edit C P) e σ, ℓ) U) : LookInv L D w (σ, ℓ) U := by
  obtain ⟨R, hR, hle⟩ := h
  rcases ResF.inv_edit hR with rfl | ⟨R_C, rfl, _⟩ | ⟨R_C, R_σ, rfl, _, _, h'⟩
  · exact ⟨σ, .keep, (leR_dead_left_iff he).1 hle⟩
  · exact ⟨σ, .keep, (leR_dead_left_iff he).1 hle⟩
  · exact ⟨R_σ, h', (leR_dead_left_iff he).1 hle⟩

theorem LookInv.tuple {σs Us : List (Share CAtom K B)} {ℓ : Loc}
    (h : LookInv L D w (.tuple σs, ℓ) (.tuple Us)) :
    Us.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < Us.length), LookInv L D w (σs[i], LocGeom.field ℓ i) Us[i] := by
  obtain ⟨R, hR, hle⟩ := h
  obtain ⟨ρs, rfl, hl, hs⟩ := ResF.inv_tuple hR
  obtain ⟨hl', hf⟩ := List.forall₂_iff_get.1 (leR_tuple_tuple hle)
  exact ⟨by omega, fun i h₁ h₂ => ⟨_, hs i h₁ (by omega), hf i (by omega) h₂⟩⟩

theorem LookInv.con {σs : List (Share CAtom K B)} {b b' : B} {n : Nat} {ℓ : Loc}
    {alts : List (Nat × List (Share CAtom K B))}
    (h : LookInv L D w (.variant b [(n, σs)], ℓ) (.variant b' alts)) :
    b = b' ∧ ∃ τs, (n, τs) ∈ alts ∧ τs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < τs.length), LookInv L D w (σs[i], LocGeom.cfield ℓ n i) τs[i] := by
  obtain ⟨R, hR, hle⟩ := h
  obtain ⟨ρs, rfl, hl, hs⟩ := ResF.inv_con hR
  obtain ⟨e, hall⟩ := leR_variant_variant (by simp) hle
  obtain ⟨⟨n', τs⟩, ha, hn, f⟩ := hall (n, ρs) (by simp)
  simp only at hn f; subst hn
  obtain ⟨hl', hf⟩ := List.forall₂_iff_get.1 f
  exact ⟨e, τs, ha, by omega, fun i h₁ h₂ => ⟨_, hs i h₁ (by omega), hf i (by omega) h₂⟩⟩

/-- The constructor step against a bound of one alternative: the same tag and the fields. -/
theorem LookInv.con_one {σs us : List (Share CAtom K B)} {b b' : B} {n n' : Nat} {ℓ : Loc}
    (h : LookInv L D w (.variant b [(n, σs)], ℓ) (.variant b' [(n', us)])) :
    b = b' ∧ n = n' ∧ us.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < us.length), LookInv L D w (σs[i], LocGeom.cfield ℓ n i) us[i] := by
  obtain ⟨e, τs, hm, hl, hf⟩ := LookInv.con h
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  exact ⟨e, rfl, hl, hf⟩

theorem LookInv.ptr {σ τ : Share CAtom K B} {b t' : B} {y : Nat} {ℓ ℓ' : Loc} (hy : LocGeom.addr ℓ' = y)
    (h : LookInv L D w (.ptr b (.pin y σ), ℓ) (.ptr t' τ)) :
    (Share.ptr t' τ).hollow (dead w) = true ∨
      (b = t' ∧ (LookInv L D w (σ, ℓ') τ ∨ (Leaf.isRef (K := K) t' = true ∧ τ.hollow (dead w) = true))) := by
  obtain ⟨R, hR, hle⟩ := h
  obtain ⟨ρ, rfl, h'⟩ := ResF.inv_ptrAt hy hR
  rcases leR_ptr_ptr hle with hh | ⟨e, _, r | r⟩
  · exact .inl hh
  · exact .inr ⟨e, .inl ⟨ρ, h', pin_leR_iff.1 r⟩⟩
  · exact .inr ⟨e, .inr r⟩

/-- The pointer step against a bound pointee that is not hollow: the same tag and the pointee. -/
theorem LookInv.ptr_live {σ τ : Share CAtom K B} {b t' : B} {y : Nat} {ℓ ℓ' : Loc} (hy : LocGeom.addr ℓ' = y)
    (hτ : τ.hollow (dead w) = false)
    (h : LookInv L D w (.ptr b (.pin y σ), ℓ) (.ptr t' τ)) : b = t' ∧ LookInv L D w (σ, ℓ') τ := by
  rcases LookInv.ptr hy h with hh | ⟨e, r | ⟨-, hh⟩⟩
  · simp [Share.hollow, hτ] at hh
  · exact ⟨e, r⟩
  · rw [hτ] at hh; cases hh

private theorem none_leR_edit {L₀ : Layout B} {C P σ' : Share CAtom K B} {a : Slot} (ha : dead w a = false)
    (h : w ⊩ .none L₀ ≤ʳ .life (.edit C P) a σ') : False := by
  have m := leR_iff.1 h w le_rfl
  rw [Share.hdR_life (by simp)] at m
  simp only [ha, Bool.false_eq_true, ↓reduceIte, Access.headR] at m
  split_ifs at m <;> simp [Share.hdR, Head.MatchR, Head.MatchS, Head.hollow, Head.isAbsurd] at m

/-- KEY: the witness's key over `none` below a live edit bound is alive; its content is below the bound's. -/
theorem LookInv.key {C P C' P' σ' : Share CAtom K B} {e a' : Slot} {L₀ : Layout B} {ℓ : Loc}
    (ha' : dead w a' = false) (h : LookInv L D w (.life (.edit C P) e (.none L₀), ℓ) (.life (.edit C' P') a' σ')) :
    dead w e = false ∧ (∀ u, w ≤ u → dead u e = true → dead u a' = true) ∧ LookInv L D w (C, ℓ) C' := by
  obtain ⟨R, hR, hle⟩ := h
  cases he : dead w e
  · rcases ResF.inv_edit hR with rfl | ⟨R_C, rfl, h'⟩ | ⟨R_C, R_σ, rfl, _, h', hσ⟩
    · obtain ⟨r, o⟩ := edit_leR_content he rfl ha' hle
      exact ⟨rfl, o, ⟨C, .keep, r⟩⟩
    · obtain ⟨r, o⟩ := edit_leR_content he rfl ha' hle
      exact ⟨rfl, o, ⟨R_C, h', r⟩⟩
    · rw [ResF.inv_noneLeaf hσ] at hle
      obtain ⟨r, o⟩ := edit_leR_content he rfl ha' hle
      exact ⟨rfl, o, ⟨R_C, h', r⟩⟩
  · exfalso
    rcases ResF.inv_edit hR with rfl | ⟨R_C, rfl, h'⟩ | ⟨R_C, R_σ, rfl, _, h', hσ⟩
    · exact none_leR_edit ha' ((leR_dead_left_iff he).1 hle)
    · exact none_leR_edit ha' ((leR_dead_left_iff he).1 hle)
    · rw [ResF.inv_noneLeaf hσ] at hle
      exact none_leR_edit ha' ((leR_dead_left_iff he).1 hle)

/-- OWN (`core-r8.md` §4.2): a live witness edit node with a hollow continuation below a live edit bound. -/
theorem LookInv.own (hD : ∀ a, D a → a ∈ w.dead) {C P κ C' P' κ' : Share CAtom K B} {e e' : Slot} {ℓ : Loc}
    (he : dead w e = false) (hκ : κ.hollow (dead w) = true) (he' : dead w e' = false)
    (h : LookInv L D w (.life (.edit C P) e κ, ℓ) (.life (.edit C' P') e' κ')) :
    (∀ u, w ≤ u → dead u e = true → dead u e' = true) ∧ LookInv L D w (C, ℓ) C' := by
  obtain ⟨R, hR, hle⟩ := h
  rcases ResF.inv_edit hR with rfl | ⟨R_C, rfl, h'⟩ | ⟨R_C, R_σ, rfl, hd, _, _⟩
  · obtain ⟨r, o⟩ := edit_leR_content he hκ he' hle
    exact ⟨o, ⟨C, .keep, r⟩⟩
  · obtain ⟨r, o⟩ := edit_leR_content he hκ he' hle
    exact ⟨o, ⟨R_C, h', r⟩⟩
  · rw [dead_of_D hD hd] at he; cases he

/-- RD (`core-r8.md` §4.2): a read node below a live read bound is alive; its annotation is below the bound's. -/
theorem LookInv.rd {ρ T : Share CAtom K B} {a a' : Slot} {L₀ L₁ : Layout B} {ℓ : Loc} (ha' : dead w a' = false)
    (h : LookInv L D w (.life (.read ρ) a (.none L₀), ℓ) (.life (.read T) a' (.none L₁))) :
    dead w a = false ∧ LookInv L D w (ρ, ℓ) T := by
  obtain ⟨R, hR, hle⟩ := h
  obtain ⟨ρ', hρ, r⟩ : ∃ ρ', ResF true L D (ρ, ℓ) ρ' ∧ w ⊩ .life (.read ρ') a (.none L₀) ≤ʳ
      .life (.read T) a' (.none L₁) := by
    rcases ResF.inv_read hR with rfl | ⟨ρ', L₂, _, e, rfl, h'⟩
    · exact ⟨ρ, .keep, hle⟩
    · cases e; exact ⟨ρ', h', hle⟩
  have m := leR_iff.1 r w le_rfl
  rw [Share.hdR_life (by simp), Share.hdR_life (by simp)] at m
  cases ha : dead w a
  · simp only [ha, ha', Bool.false_eq_true, ↓reduceIte, Access.headR, Access.head, Head.MatchR, Head.MatchS,
      Head.hollow, false_and, false_or] at m
    exact ⟨rfl, ρ', hρ, m.2⟩
  · simp [ha, ha', Share.hdR, Head.MatchR, Head.MatchS, Head.hollow] at m

end Rows

section Stored

variable {w : World} {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

/-- RES-HEAD (i) with the fields: the stored one-alternative variant under an unfolded one. -/
theorem nav_con {r_c : Share CAtom K B} {ℓ : Loc} {b : B} {n : Nat} {ρs : List (Share CAtom K B)}
    (h : ResF f L D (r_c, ℓ) (.variant b [(n, ρs)])) (hn : NoClaimTop r_c (.variant b [(n, ρs)])) :
    ∃ σs, r_c = .variant b [(n, σs)] ∧ ρs.length = σs.length ∧
      ∀ i (h₁ : i < σs.length) (h₂ : i < ρs.length), ResF f L D (σs[i], LocGeom.cfield ℓ n i) ρs[i] := by
  obtain ⟨alts_c, rfl, -⟩ := ResF.head_variant h hn
  rcases ResF.inv_variant h with e | ⟨n', σs, ρs', rfl, e, hl, hs⟩
  · cases e
    exact ⟨ρs, rfl, rfl, fun _ _ _ => .keep⟩
  · simp only [Share.variant.injEq, List.cons.injEq, Prod.mk.injEq, and_true, true_and] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨σs, rfl, hl, hs⟩

end Stored

/-- A realised node (`rawI`): one alternative per variant, no `nom`, pinned pointers, a live edit node over a hollow
    continuation (FACE), read nodes over `none`. -/
def NodeOk (w : World) : Share CAtom K B → Prop
  | .variant _ alts => ∃ n σs, alts = [(n, σs)]
  | .ex _ σ => ∃ b n σs, σ = .variant b [(n, σs)]
  | .nom .. => False
  | .ptr _ τ => ∃ y X, τ = .pin y X
  | .life (.edit _ _) e κ => dead w e = false → κ.hollow (dead w) = true
  | .life (.read _) _ κ => ∃ L₀, κ = .none L₀
  | _ => True

/-- The nodes the look passes without a path step: pins, lenders, dead claims, dead edit nodes. -/
def Transp (w : World) : Share CAtom K B → Prop
  | .pin .. => True
  | .life .show .. => True
  | .life .none t _ => dead w t = true
  | .life (.edit _ _) e _ => dead w e = true
  | _ => False

/-- A head that matches no structural bound step. -/
def Head.Inert (h : Head CAtom K B) : Prop :=
  (∃ k, h = .val k) ∨ (∃ L, h = .empty L) ∨ (∃ L, h = .none L) ∨ (∃ T L, h = .read T L) ∨
    (∃ n ats b, h = .fn n ats b) ∨ (∃ ats b alts, h = .ex ats b alts)

section Shape

variable {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

theorem res_hdR_cases (hD : ∀ a, D a → a ∈ w.dead) {σ R : Share CAtom K B} {ℓ : Loc} (hok : NodeOk w σ)
    (hT : ¬ Transp w σ) (hR : Res L D (σ, ℓ) R) :
    (∃ σs ρs, σ = .tuple σs ∧ R.hdR (dead w) = .tuple ρs) ∨
    (∃ b n σs ρs, σ = .variant b [(n, σs)] ∧ R.hdR (dead w) = .variant b [(n, ρs)]) ∨
    (∃ b y X ρ, σ = .ptr b (.pin y X) ∧ R.hdR (dead w) = .ptr b (.pin y ρ)) ∨
    (∃ C P e κ C' L', σ = .life (.edit C P) e κ ∧ dead w e = false ∧ κ.hollow (dead w) = true ∧
      R.hdR (dead w) = .edit C' P e κ L') ∨
    Head.Inert (R.hdR (dead w)) := by
  match σ, hok, hT, hR with
  | .val k, _, _, hR => cases hR; exact .inr (.inr (.inr (.inr (.inl ⟨k, rfl⟩))))
  | .empty L₀, _, _, hR => cases hR; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨L₀, rfl⟩)))))
  | .none L₀, _, _, hR => cases hR; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨L₀, rfl⟩))))))
  | .fn n ats b, _, _, hR =>
    cases hR; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨n, ats, b, rfl⟩))))))))
  | .ex ats σ', ⟨b, n, σs, e⟩, _, hR =>
    subst e
    obtain ⟨ρs, rfl, -⟩ := ResF.inv_exCon hR
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨ats, b, [(n, ρs)], rfl⟩))))))))
  | .tuple σs, _, _, hR =>
    obtain ⟨ρs, rfl, -⟩ := ResF.inv_tuple hR
    exact .inl ⟨σs, ρs, rfl, rfl⟩
  | .variant b alts, ⟨n, σs, e⟩, _, hR =>
    subst e
    obtain ⟨ρs, rfl, -⟩ := ResF.inv_con hR
    exact .inr (.inl ⟨b, n, σs, ρs, rfl, rfl⟩)
  | .ptr b τ, ⟨y, X, e⟩, _, hR =>
    subst e
    rcases ResF.inv_ptr hR with rfl | ⟨y', X', ℓ', ρ, e, -, rfl, -⟩
    · exact .inr (.inr (.inl ⟨b, y, X, X, rfl, rfl⟩))
    · cases e; exact .inr (.inr (.inl ⟨b, y, X, ρ, rfl, rfl⟩))
  | .pin .., _, hT, _ => exact absurd trivial hT
  | .life .show .., _, hT, _ => exact absurd trivial hT
  | .life .none t P, _, hT, hR =>
    have ht : dead w t = false := Bool.eq_false_iff.2 fun h => hT h
    rcases ResF.inv_none hR with rfl | ⟨_, hd, _⟩
    · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨P.layout, ?_⟩))))))
      rw [Share.hdR_life (by simp)]; simp [ht]
    · rw [dead_of_D hD hd] at ht; cases ht
  | .life (.edit C P) e κ, hok, hT, hR =>
    have he : dead w e = false := Bool.eq_false_iff.2 fun h => hT h
    have hκ : κ.hollow (dead w) = true := hok he
    have hh : ∀ C', (Share.life (.edit C' P) e κ).hdR (dead w) = .edit C' P e κ κ.layout := fun C' => by
      rw [Share.hdR_life (by simp)]; simp [he, hκ]
    rcases ResF.inv_edit hR with rfl | ⟨R_C, rfl, -⟩ | ⟨_, _, rfl, hd, -⟩
    · exact .inr (.inr (.inr (.inl ⟨C, P, e, κ, C, _, rfl, he, hκ, hh C⟩)))
    · exact .inr (.inr (.inr (.inl ⟨C, P, e, κ, R_C, _, rfl, he, hκ, hh R_C⟩)))
    · rw [dead_of_D hD hd] at he; cases he
  | .life (.read T) a κ, ⟨L₀, e⟩, _, hR =>
    subst e
    have hr : ∀ T', Head.Inert ((Share.life (.read T') a (.none L₀) : Share CAtom K B).hdR (dead w)) := fun T' => by
      rw [Share.hdR_life (by simp)]
      cases ha : dead w a
      · exact .inr (.inr (.inr (.inl ⟨T', (Share.none L₀ : Share CAtom K B).layout, by simp⟩)))
      · exact .inr (.inr (.inl ⟨L₀, by simp [Share.hdR]⟩))
    rcases ResF.inv_read hR with rfl | ⟨T', _, _, e, rfl, -⟩
    · exact .inr (.inr (.inr (.inr (hr T))))
    · cases e; exact .inr (.inr (.inr (.inr (hr T'))))

private theorem inert_not_match {h h' : Head CAtom K B} (hi : Head.Inert h) (hh : h'.hollow (dead w) = false)
    (hk : (∃ σs, h' = .tuple σs) ∨ (∃ b alts, h' = .variant b alts) ∨ (∃ b τ, h' = .ptr b τ) ∨
      (∃ C P a κ L₁, h' = .edit C P a κ L₁) ∨ ∃ L₁, h' = .absurd L₁)
    (m : h.MatchR LeR w h') : False := by
  rcases m with ⟨m, -⟩ | m
  · rw [hh] at m; cases m
  · rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    rcases hk with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
    simp [Head.MatchS, Head.isAbsurd] at m

/-- SHAPE (`core-r8.md` §4.3): a realised witness node facing a tuple step is a tuple, or the look passes it. -/
theorem LookInv.shape_tuple (hD : ∀ a, D a → a ∈ w.dead) {σ : Share CAtom K B} {Us : List (Share CAtom K B)}
    {ℓ : Loc} (hok : NodeOk w σ) (h : LookInv L D w (σ, ℓ) (.tuple Us)) :
    Transp w σ ∨ ∃ σs, σ = .tuple σs := by
  by_cases hT : Transp w σ
  · exact .inl hT
  obtain ⟨R, hR, hle⟩ := h
  have m := leR_iff.1 hle w le_rfl
  simp only [Share.hdR] at m
  have hk : ∃ σs, (Head.tuple Us : Head CAtom K B) = .tuple σs := ⟨_, rfl⟩
  rcases res_hdR_cases hD hok hT hR with ⟨σs, _, rfl, -⟩ | ⟨_, _, _, _, -, e⟩ | ⟨_, _, _, _, -, e⟩ |
    ⟨_, _, _, _, _, _, -, -, -, e⟩ | hi
  · exact .inr ⟨σs, rfl⟩
  all_goals first
    | (rw [e] at m; rcases m with ⟨m, -⟩ | m <;> simp [Head.hollow, Head.MatchS] at m)
    | exact (inert_not_match hi rfl (.inl hk) m).elim

/-- SHAPE at a constructor step: a one-alternative variant of the bound's tag and constructor. -/
theorem LookInv.shape_con (hD : ∀ a, D a → a ∈ w.dead) {σ : Share CAtom K B} {b : B} {n : Nat}
    {us : List (Share CAtom K B)} {ℓ : Loc} (hok : NodeOk w σ) (h : LookInv L D w (σ, ℓ) (.variant b [(n, us)])) :
    Transp w σ ∨ ∃ σs, σ = .variant b [(n, σs)] := by
  by_cases hT : Transp w σ
  · exact .inl hT
  have h' := h
  obtain ⟨R, hR, hle⟩ := h
  have m := leR_iff.1 hle w le_rfl
  simp only [Share.hdR] at m
  have hk : ∃ b' alts, (Head.variant b [(n, us)] : Head CAtom K B) = .variant b' alts := ⟨_, _, rfl⟩
  rcases res_hdR_cases hD hok hT hR with ⟨_, _, -, e⟩ | ⟨b', n', σs, _, rfl, -⟩ | ⟨_, _, _, _, -, e⟩ |
    ⟨_, _, _, _, _, _, -, -, -, e⟩ | hi
  · rw [e] at m; rcases m with ⟨m, -⟩ | m <;> simp [Head.hollow, Head.MatchS] at m
  · obtain ⟨rfl, rfl, -⟩ := LookInv.con_one h'
    exact .inr ⟨σs, rfl⟩
  all_goals first
    | (rw [e] at m; rcases m with ⟨m, -⟩ | m <;> simp [Head.hollow, Head.MatchS] at m)
    | exact (inert_not_match hi rfl (.inr (.inl hk)) m).elim

/-- SHAPE at a pointer step whose bound is not hollow: a pinned pointer of the bound's tag. -/
theorem LookInv.shape_ptr (hD : ∀ a, D a → a ∈ w.dead) {σ u : Share CAtom K B} {b : B} {ℓ : Loc}
    (hok : NodeOk w σ) (hu : (Share.ptr b u).hollow (dead w) = false) (h : LookInv L D w (σ, ℓ) (.ptr b u)) :
    Transp w σ ∨ ∃ y X, σ = .ptr b (.pin y X) := by
  by_cases hT : Transp w σ
  · exact .inl hT
  obtain ⟨R, hR, hle⟩ := h
  have m := leR_iff.1 hle w le_rfl
  simp only [Share.hdR] at m
  have hh : (Head.ptr b u : Head CAtom K B).hollow (dead w) = false := by simpa [Head.hollow, Share.hollow] using hu
  have hk : ∃ b' τ, (Head.ptr b u : Head CAtom K B) = .ptr b' τ := ⟨_, _, rfl⟩
  rcases res_hdR_cases hD hok hT hR with ⟨_, _, -, e⟩ | ⟨_, _, _, _, -, e⟩ | ⟨b', y, X, _, rfl, e⟩ |
    ⟨_, _, _, _, _, _, -, -, -, e⟩ | hi
  · rw [e] at m; rcases m with ⟨m, -⟩ | m
    · rw [hh] at m; cases m
    · simp [Head.MatchS] at m
  · rw [e] at m; rcases m with ⟨m, -⟩ | m
    · rw [hh] at m; cases m
    · simp [Head.MatchS] at m
  · rw [e] at m; rcases m with ⟨m, -⟩ | m
    · rw [hh] at m; cases m
    · simp only [Head.MatchS] at m; obtain ⟨rfl, -⟩ := m; exact .inr ⟨y, X, rfl⟩
  · rw [e] at m; rcases m with ⟨m, -⟩ | m
    · rw [hh] at m; cases m
    · simp [Head.MatchS] at m
  · exact (inert_not_match hi hh (.inr (.inr (.inl hk))) m).elim

/-- SHAPE at a key or owner step (K2): a live edit node over a hollow continuation. -/
theorem LookInv.shape_edit (hD : ∀ a, D a → a ∈ w.dead) {σ C_U P_U κ_U : Share CAtom K B} {a' : Slot} {ℓ : Loc}
    (hok : NodeOk w σ) (ha' : dead w a' = false) (h : LookInv L D w (σ, ℓ) (.life (.edit C_U P_U) a' κ_U)) :
    Transp w σ ∨ ∃ C P e κ, σ = .life (.edit C P) e κ ∧ dead w e = false ∧ κ.hollow (dead w) = true := by
  by_cases hT : Transp w σ
  · exact .inl hT
  obtain ⟨R, hR, hle⟩ := h
  have m := leR_iff.1 hle w le_rfl
  rw [Share.hdR_life (by simp)] at m
  simp only [ha', Bool.false_eq_true, ↓reduceIte, Access.headR] at m
  have hk : ∀ h' : Head CAtom K B, h' = (if κ_U.hollow (dead w) then .edit C_U P_U a' κ_U κ_U.layout
      else .absurd κ_U.layout) → h'.hollow (dead w) = false ∧
      ((∃ σs, h' = .tuple σs) ∨ (∃ b alts, h' = .variant b alts) ∨ (∃ b τ, h' = .ptr b τ) ∨
        (∃ C P a κ L₁, h' = .edit C P a κ L₁) ∨ ∃ L₁, h' = .absurd L₁) := by
    intro h' e; subst e; split_ifs
    · exact ⟨rfl, .inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩)))⟩
    · exact ⟨rfl, .inr (.inr (.inr (.inr ⟨_, rfl⟩)))⟩
  obtain ⟨hh, hkk⟩ := hk _ rfl
  rcases res_hdR_cases hD hok hT hR with ⟨_, _, -, e⟩ | ⟨_, _, _, _, -, e⟩ | ⟨_, _, _, _, -, e⟩ |
    ⟨C, P, e', κ, _, _, rfl, he, hκ, -⟩ | hi
  · rw [e] at m; split_ifs at m <;> rcases m with ⟨m, -⟩ | m <;> simp [Head.hollow, Head.MatchS] at m
  · rw [e] at m; split_ifs at m <;> rcases m with ⟨m, -⟩ | m <;> simp [Head.hollow, Head.MatchS] at m
  · rw [e] at m; split_ifs at m <;> rcases m with ⟨m, -⟩ | m <;> simp [Head.hollow, Head.MatchS] at m
  · exact .inr ⟨C, P, e', κ, rfl, he, hκ⟩
  · exact (inert_not_match hi hh hkk m).elim

end Shape

end BorrowCheck.BL.ResCore
