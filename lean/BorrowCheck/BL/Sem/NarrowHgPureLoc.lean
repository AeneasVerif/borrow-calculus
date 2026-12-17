module

public import BorrowCheck.BL.Sem.NarrowHPureLoc
public import BorrowCheck.BL.Sem.NarrowGPureLoc

@[expose] public noncomputable section

/-! The owner's narrowing at `LeHf` with its eighth conjunct (`narrowHg`, `narrowHg_show`) along the walk `STKg4`: the
    bound's lender `shr` is transparent, a `key` / `own` step reads the witness's owner node through Lemma D (FACE +
    K2 give the eight conjuncts: the link `(L)` and the paying fact `(Π)` of the continuations). The bound's owner
    continuation is asked K4 (`STKg4`); without it the statement fails (see `g3-state.md`). -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC
open Worlds (dead dead_mono)

section Order

variable {W A K B : Type} [Worlds W A] [Leaf K B] [LeafLe W K]

variable {w : W}

/-- Lemma D: under FACE (`a` alive, `κ` hollow) and K2 (`a'` alive) the frozen relation at two owner nodes gives the
    eight conjuncts. -/
theorem leF_owner_link {X : Rel W A K B} {C P κ C' P' κ' : Share A K B} {a a' : A}
    (ha : dead w a = false) (hκ : κ.hollow (dead w) = true) (ha' : dead w a' = false)
    (h : LeF X w (.life (.edit C P) a κ) (.life (.edit C' P') a' κ')) :
    κ'.hollow (dead w) = true ∧ LeF X w C C' ∧ X w P' P ∧ LeF X w κ κ' ∧
      (∀ u, w ≤ u → dead u a → dead u a') ∧ (∀ u, w ≤ u → dead u a → X u C C') ∧ PayCl X w κ κ' := by
  have m := leF_iff.1 h w le_rfl
  rw [Share.hdR_life (by simp), Share.hdR_life (by simp)] at m
  simp only [ha, ha', Bool.false_eq_true, ↓reduceIte, Access.headR, hκ] at m
  by_cases hκ' : κ'.hollow (dead w) = true
  · simp only [hκ', ↓reduceIte] at m
    rcases m with ⟨hh, -⟩ | m
    · simp [Head.hollow] at hh
    · simp only [Head.MatchSfQ] at m
      obtain ⟨-, h1, -, h2, h3, h4, h5, h6⟩ := m
      exact ⟨hκ', h1, h4, h2, h3, h5, h6⟩
  · simp only [hκ', Bool.false_eq_true, ↓reduceIte] at m
    rcases m with ⟨hh, -⟩ | m
    · simp [Head.hollow] at hh
    · simp [Head.MatchSfQ, Head.isAbsurd] at m

theorem Share.hd_edit_alive {d : A → Bool} {C P κ C₀ P₀ σ₀ : Share A K B} {a a₀ : A} {L₀ : Layout B}
    (ha : d a = false) (e : (Share.life (.edit C P) a κ).hd d = .edit C₀ P₀ a₀ σ₀ L₀) : C₀ = C := by
  rw [Share.hd_alive ha] at e; simp only [Access.head] at e
  split at e
  · cases e; rfl
  · cases e

theorem Share.hdR_edit_alive {d : A → Bool} {C P κ C₀ P₀ σ₀ : Share A K B} {a a₀ : A} {L₀ : Layout B}
    (ha : d a = false) (e : (Share.life (.edit C P) a κ).hdR d = .edit C₀ P₀ a₀ σ₀ L₀) : C₀ = C := by
  rw [Share.hdR_life (by simp)] at e
  simp only [ha, Bool.false_eq_true, ↓reduceIte, Access.headR] at e
  split at e
  · cases e; rfl
  · cases e

private theorem alive_of_link {a a' : A} {v : W} (hv : w ≤ v) (hlink : ∀ u, w ≤ u → dead u a → dead u a')
    (ha' : dead v a' = false) : dead v a = false := by
  cases h : dead v a
  · rfl
  · have := hlink v hv h; rw [ha'] at this; cases this

section Layers

variable {C C_U C_U' P₁ P_U κ κ_U : Share A K B} {a a' : A}

/-- The owner's heads at a `key` / `own` step, by the link `(L)` in place of K3. -/
theorem NHdH.editG (hlink : ∀ u, w ≤ u → dead u a → dead u a') (hF : NFullH w C C_U C_U') :
    NHdH w (.life (.edit C P₁) a κ) (.life (.edit C_U P_U) a' κ_U) (.life (.edit C_U' P_U) a' κ_U) :=
  fun v hv h => by
  have m := ((leHf_iff.1 h).1 v le_rfl).1
  cases ha' : dead v a'
  · have ha := alive_of_link hv hlink ha'
    rw [Share.hd_alive (σ := κ_U) ha'] at m
    rw [Share.hd_alive (σ := κ_U) ha']
    simp only [Access.head] at m ⊢
    split_ifs at m ⊢
    · rw [Head.match_edit] at m ⊢
      rcases m with ⟨C₀, P₀, a₀, σ₀, e, h1, h2, h3, h4⟩ | hm
      · obtain rfl := Share.hd_edit_alive ha e
        exact .inl ⟨C₀, P₀, a₀, σ₀, e, hF v hv h1, h2, h3, h4⟩
      · exact .inr hm
    · exact m
  · rw [Share.hd_dead (σ := κ_U) ha'] at m
    rw [Share.hd_dead (σ := κ_U) ha']
    exact m

/-- The frozen head at a `key` / `own` step, by the link `(L)` in place of K3. -/
theorem NFz.editG (hlink : ∀ u, w ≤ u → dead u a → dead u a') (hF : NFullH w C C_U C_U') (h : NFz w C C_U C_U') :
    NFz w (.life (.edit C P₁) a κ) (.life (.edit C_U P_U) a' κ_U) (.life (.edit C_U' P_U) a' κ_U) :=
  fun v hv h' => leF_iff.2 fun t ht => by
  have m := leF_iff.1 h' t ht
  rw [Share.hdR_life (π := .edit C_U P_U) (a := a') (by simp)] at m
  rw [Share.hdR_life (π := .edit C_U' P_U) (a := a') (by simp)]
  cases ha' : dead t a'
  · have ha := alive_of_link (hv.trans ht) hlink ha'
    simp only [ha', Bool.false_eq_true, ↓reduceIte, Access.headR] at m ⊢
    split_ifs at m ⊢
    · rcases m with ⟨hh, -⟩ | m
      · simp [Head.hollow] at hh
      · right
        rw [Head.matchSf_edit_iff] at m ⊢
        rcases m with ⟨C₀, P₀, a₀, σ₀, e, h1, h2, h3, h4, h5, h6⟩ | hm
        · obtain rfl := Share.hdR_edit_alive ha e
          exact .inl ⟨C₀, P₀, a₀, σ₀, e, h t (hv.trans ht) h1, h2, h3, h4, h5,
            fun u hu hd => hF u ((hv.trans ht).trans hu) (h6.1 u hu hd), h6.2⟩
        · exact .inr hm
    · exact m
  · simp only [ha', ↓reduceIte] at m ⊢
    exact m

/-- The dues at a `key` / `own` step: a due of the witness's continuation is paid by `(Π)`, kept in `U'`. -/
theorem NPayH.editG (hPi : PayCl LeHf w κ κ_U) (hl : C_U'.layout = C_U.layout) (hF : NFullH w C C_U C_U')
    (h : NPayH w C C_U C_U') :
    NPayH w (.life (.edit C P₁) a κ) (.life (.edit C_U P_U) a' κ_U) (.life (.edit C_U' P_U) a' κ_U) := by
  intro v hv π k X Y hm X' Y' hm' h1 h2
  cases hm with
  | cont hm =>
    rcases hPi v hv π k X Y hm with h | ⟨C'', P'', hm'', h1', h2'⟩
    · exact .inl h
    · exact .inr ⟨C'', P'', .cont hm'', h1', h2'⟩
  | here hd =>
    cases hm' with
    | cont hm' => exact .inr ⟨X', Y', .cont hm', h1, h2⟩
    | here hd' => exact .inr ⟨C_U', P_U, .here hd', hF v hv h1, h2⟩
  | hereTop hd hn =>
    cases hm' with
    | cont hm' => exact .inr ⟨X', Y', .cont hm', h1, h2⟩
    | hereTop hd' hn' => exact .inr ⟨C_U', _, .hereTop hd' hn', hF v hv h1, by rw [hl]; exact h2⟩
  | content hm =>
    cases hm' with
    | cont hm' => exact .inr ⟨X', Y', .cont hm', h1, h2⟩
    | content hm' =>
      rcases h v hv _ k X Y hm X' Y' hm' h1 h2 with h | ⟨C'', P'', hm'', h1', h2'⟩
      · exact .inl h
      · exact .inr ⟨C'', P'', .content hm'', h1', h2'⟩

end Layers

section Shr

variable {x u u' : Share A K B} {m : A}

theorem NFz.shr (h : NFz w x u u') : NFz w x (.life .show m u) (.life .show m u') := fun v hv h' =>
  leF_transfer (fun _ _ => ⟨rfl, Share.hdR_show⟩) (h v hv (leF_transfer (fun _ _ => ⟨rfl, Share.hdR_show.symm⟩) h'))

theorem NPayH.shr (h : NPayH w x u u') : NPayH w x (.life .show m u) (.life .show m u') := by
  intro v hv π k C P hm C' P' hm' h1 h2
  cases hm' with
  | cont hm' =>
    rcases h v hv π k C P hm C' P' hm' h1 h2 with h | ⟨C'', P'', hm'', h1', h2'⟩
    · exact .inl h
    · exact .inr ⟨C'', P'', .cont hm'', h1', h2'⟩

theorem NHdH.shr (hl : u'.layout = u.layout) (hh : ∀ d, u'.hollow d = u.hollow d) (h : NHdH w x u u') :
    NHdH w x (.life .show m u) (.life .show m u') := fun v hv hp => by
  cases hm : dead v m
  · have mt := ((leHf_iff.1 hp).1 v le_rfl).1
    rw [Share.hd_alive hm] at mt ⊢
    simp only [Access.head, Head.match_show] at mt ⊢
    rw [hl, hh]; exact mt
  · rw [Share.hd_dead hm]; exact h v hv ((leHf_show_iff.1 hp).2.2 v le_rfl hm)

/-- The witness's lender against a bound whose head the write keeps vacant or a lender of the same hollowness. -/
theorem NHdH.lendG {σ U U' : Share A K B} {a : A}
    (ho : ∀ d, (∀ L, U.hd d = .none L → U'.hd d = .none L) ∧
      ∀ T L, U.hd d = .show T L → ∃ T', U'.hd d = .show T' L ∧ T'.hollow d = T.hollow d)
    (h : NHdH w σ U U') : NHdH w (.life .show a σ) U U' := fun v hv hl => by
  cases ha : dead v a
  · have m := ((leHf_iff.1 hl).1 v le_rfl).1
    rw [Share.hd_alive ha] at m ⊢
    simp only [Access.head] at m ⊢
    rcases Head.match_show_left m with ⟨L, e⟩ | ⟨T, L, e⟩
    · rw [(ho _).1 L e]; rw [e] at m; exact m
    · obtain ⟨T', e', hT⟩ := (ho _).2 T L e
      rw [e']; rw [e] at m
      simp only [Head.match_show] at m ⊢
      rcases m with ⟨L₀, h0, -⟩ | ⟨h1, h2⟩
      · cases h0
      · exact .inr ⟨h1, fun hs => by rw [hT]; exact h2 hs⟩
  · rw [Share.hd_dead ha]; exact h v hv ((show_leHf_dead ha).1 hl)

end Shr

section Descend

theorem leF_tuple_get {X : Rel W A K B} {ys Us : List (Share A K B)} {i : Nat} {u : Share A K B}
    (hi : i < ys.length) (hu : Us[i]? = some u) (h : LeF X w (.tuple ys) (.tuple Us)) : LeF X w ys[i] u := by
  have m := leF_iff.1 h w le_rfl
  simp only [Share.hdR] at m
  rcases m with ⟨hh, -⟩ | hf
  · simp [Head.hollow] at hh
  simp only [Head.MatchSfQ] at hf
  obtain ⟨_, hUi⟩ := List.getElem?_eq_some_iff.1 hu
  have := (List.forall₂_iff_get.1 hf).2 i hi (by rw [← (List.forall₂_iff_get.1 hf).1]; exact hi)
  simp only [List.get_eq_getElem] at this
  rw [hUi] at this
  exact this

theorem leF_con_get {X : Rel W A K B} {b : B} {n j : Nat} {ys us : List (Share A K B)} {u : Share A K B}
    (hj : j < ys.length) (hu : us[j]? = some u) (h : LeF X w (.variant b [(n, ys)]) (.variant b [(n, us)])) :
    LeF X w ys[j] u := by
  have m := leF_iff.1 h w le_rfl
  rw [Share.hdR_variant (by simp), Share.hdR_variant (by simp)] at m
  rcases m with ⟨hh, -⟩ | m
  · simp [Head.hollow] at hh
  obtain ⟨-, hall⟩ := m
  obtain ⟨a', ha', -, hf⟩ := hall _ (List.mem_singleton_self _)
  rw [List.mem_singleton] at ha'
  subst ha'
  simp only at hf
  obtain ⟨_, hUj⟩ := List.getElem?_eq_some_iff.1 hu
  have := (List.forall₂_iff_get.1 hf).2 j hj (by rw [← (List.forall₂_iff_get.1 hf).1]; exact hj)
  simp only [List.get_eq_getElem] at this
  rw [hUj] at this
  exact this

theorem leF_ptr_get {X : Rel W A K B} {b : B} {y u : Share A K B} (hu : u.hollow (dead w) = false)
    (h : LeF X w (.ptr b y) (.ptr b u)) : LeF X w y u := by
  have m := leF_iff.1 h w le_rfl
  simp only [Share.hdR] at m
  rcases m with ⟨hh, -⟩ | ⟨-, -, m | ⟨-, hh, -⟩⟩
  · simp [Head.hollow, hu] at hh
  · exact m
  · rw [hu] at hh; cases hh

end Descend

end Order

end BorrowCheck.BL
