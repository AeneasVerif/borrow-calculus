module

public import BorrowCheck.BL.Sem.NarrowLPureLoc
public import BorrowCheck.BL.Sem.SubPlusLoc

@[expose] public noncomputable section

/-! L4, located: block B's pure part at a read node — the owner's descent D6 along the walk (`STKgQ.leR_get`,
    `STKgQ.leR_cell`), the reader's narrowing `NRead` with its rows, the record `EndsAt` of the look, `narrowR`,
    `EndsAt.res`, `EndsAt.er`, and READS-REACH at the end and at a nested read node. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL

open Worlds (dead dead_mono)

section Order

variable {W A K B : Type} [Worlds W A] [Leaf K B] [LeafLe W K] {w : W}

theorem leR_dead_left_iff {π : Access A K B} {a : A} {σ τ : Share A K B} (ha : dead w a = true) :
    w ⊩ .life π a σ ≤ʳ τ ↔ w ⊩ σ ≤ʳ τ :=
  ⟨fun h => leR_iff.2 fun v hv => by rw [← Share.hdR_dead (dead_mono hv ha)]; exact leR_iff.1 h v hv,
   fun h => leR_iff.2 fun v hv => by rw [Share.hdR_dead (dead_mono hv ha)]; exact leR_iff.1 h v hv⟩

theorem leR_dead_right_iff {π : Access A K B} {a : A} {σ τ : Share A K B} (ha : dead w a = true) :
    w ⊩ σ ≤ʳ .life π a τ ↔ w ⊩ σ ≤ʳ τ :=
  ⟨fun h => leR_iff.2 fun v hv => by
    have m := leR_iff.1 h v hv; rwa [Share.hdR_dead (dead_mono hv ha)] at m,
   fun h => leR_iff.2 fun v hv => by rw [Share.hdR_dead (π := π) (dead_mono hv ha)]; exact leR_iff.1 h v hv⟩

theorem leR_nom_right_iff {r : Share A K B} {b : B} {kc : K} {ats : List A} {σs : List (Share A K B)}
    (hz : NomAlt.allZero (Leaf.unfoldEx b kc ats σs) = true) :
    w ⊩ r ≤ʳ .nom b kc ats σs ↔ w ⊩ r ≤ʳ .variant b (Leaf.unfold b kc ats σs) :=
  ⟨fun h => leR_iff.2 fun v hv => by rw [← Share.hdR_nom hz]; exact leR_iff.1 h v hv,
   fun h => leR_iff.2 fun v hv => by rw [Share.hdR_nom hz]; exact leR_iff.1 h v hv⟩

/-- `edit_leR_inv`'s content row, at any world type and any bound continuation: a live edit node with a hollow
    continuation below a live edit bound. -/
theorem edit_leR_content {X P₀ κ C P κ' : Share A K B} {e a : A} (he : dead w e = false)
    (hκ : κ.hollow (dead w) = true) (ha : dead w a = false)
    (h : w ⊩ .life (.edit X P₀) e κ ≤ʳ .life (.edit C P) a κ') :
    w ⊩ X ≤ʳ C ∧ ∀ v, w ≤ v → dead v e = true → dead v a = true := by
  have m := leR_iff.1 h w le_rfl
  rw [Share.hdR_life (by simp), Share.hdR_life (by simp)] at m
  simp only [he, ha, Bool.false_eq_true, ↓reduceIte, Access.headR, hκ] at m
  split_ifs at m
  · simp only [Head.MatchR, Head.MatchS, Head.hollow, Bool.false_eq_true, false_and, false_or] at m
    exact ⟨m.2.1, m.2.2.2.2⟩
  · simp [Head.MatchR, Head.MatchS, Head.hollow, Head.isAbsurd] at m

end Order

section Descent

variable {W A K B : Type} [Worlds W A] [Leaf K B] [LeafLe W K] {w : W} {N : A → Prop} {Q : Share A K B → Prop}

theorem STKgQ.hollow_get {x U z : Share A K B} {P : List SStepG} (hK : STKgQ w N Q x U P z) :
    ∀ {u : Share A K B}, GetAtG u U P → u.hollow (dead w) = false → U.hollow (dead w) = false := by
  induction hK with
  | pin _ ih => exact ih
  | lend _ ih => exact ih
  | cont _ _ ih => exact ih
  | nil => intro u hG hu; cases hG; exact hu
  | tup => intro u hG hu; rfl
  | con => intro u hG hu; rfl
  | box hk => intro u hG hu; simp [Share.hollow, hk]
  | ref hk _ ih =>
    intro u hG hu
    cases hG with
    | ref _ _ hG' => simp [Share.hollow, ih hG' hu]
  | loan hm _ ih =>
    intro u hG hu
    cases hG with
    | loan hG' => simp [Share.hollow, hm, ih hG' hu]
  | shr _ ih =>
    intro u hG hu
    cases hG with
    | shr hG' => simp [Share.hollow, ih hG' hu]
  | key ha' => intro u hG hu; simp [Share.hollow, ha']
  | own ha' => intro u hG hu; simp [Share.hollow, ha']

private theorem forall₂_getElem {R : Share A K B → Share A K B → Prop} {ys Us : List (Share A K B)} {i : Nat}
    {u : Share A K B} (hf : List.Forall₂ R ys Us) (hi : i < ys.length) (hu : Us[i]? = some u) : R ys[i] u := by
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hu
  have := (List.forall₂_iff_get.1 hf).2 i hi hi'
  simpa using this

/-- D6, the descent: the read-only order of the witness below the bound passes down the walk, row by row (witness
    pin, lender, dead owner; bound dead loan, lender; tuple, constructor, box, reference, live key, live owner). -/
theorem STKgQ.leR_get (hN : ∀ e, N e → dead w e = true) {x U z : Share A K B} {P : List SStepG}
    (hK : STKgQ w N Q x U P z) {u : Share A K B} (hG : GetAtG u U P) (hu : u.hollow (dead w) = false)
    (h : w ⊩ x ≤ʳ U) : w ⊩ z ≤ʳ u := by
  induction hK generalizing u with
  | pin _ ih => exact ih hG hu (pin_leR_iff.1 h)
  | lend _ ih => exact ih hG hu (show_leR_iff.1 h)
  | cont he _ ih => exact ih hG hu ((leR_dead_left_iff (hN _ he)).1 h)
  | nil => cases hG; exact h
  | tup hi hv _ ih =>
    cases hG with
    | tup hu' hG' =>
      rw [hv] at hu'; cases hu'
      exact ih hG' hu (forall₂_getElem (leR_tuple_tuple h) hi hv)
  | con hj hv _ ih =>
    cases hG with
    | con hu' hG' =>
      rw [hv] at hu'; cases hu'
      obtain ⟨-, hall⟩ := leR_variant_variant (by simp) h
      obtain ⟨a', ha', e', hf⟩ := hall _ (List.mem_singleton_self _)
      rw [List.mem_singleton] at ha'
      subst ha'
      exact ih hG' hu (forall₂_getElem hf hj hv)
  | box hk _ ih =>
    cases hG with
    | box _ _ hG' =>
      rcases leR_ptr_ptr h with hh | ⟨-, -, h' | ⟨hk', -⟩⟩
      · simp [Share.hollow, hk] at hh
      · exact ih hG' hu h'
      · rw [hk] at hk'; cases hk'
  | ref hk hK' ih =>
    cases hG with
    | ref _ hp hG' =>
      have hn := hK'.hollow_get hG' hu
      rcases leR_ptr_ptr h with hh | ⟨-, -, h' | ⟨-, hh⟩⟩
      · simp [Share.hollow, hn] at hh
      · exact ih hG' hu h'
      · rw [hn] at hh; cases hh
  | loan hm _ ih =>
    cases hG with
    | loan hG' => exact ih hG' hu ((leR_dead_right_iff hm).1 h)
  | shr _ ih =>
    cases hG with
    | shr hG' => exact ih hG' hu (leR_show_iff.1 h)
  | key ha' ha _ ih =>
    cases hG with
    | key hG' => exact ih hG' hu (edit_leR_content ha (by simp [Share.hollow]) ha' h).1
  | own ha' ha hκ _ _ ih =>
    cases hG with
    | own hG' => exact ih hG' hu (edit_leR_content ha hκ ha' h).1

end Descent

section Read

variable {W A K B : Type} [Worlds W A] [Leaf K B] [LeafLe W K] {w : W}

/-- The reader's narrowing: wherever `x` is read below `U`, it is read below `U'`. -/
def NRead (w : W) (x U U' : Share A K B) : Prop := ∀ v, w ≤ v → v ⊩ x ≤ʳ U → v ⊩ x ≤ʳ U'

variable {σ U U' : Share A K B}

theorem NRead.pin {y : Nat} (h : NRead w σ U U') : NRead w (.pin y σ) U U' :=
  fun v hv h' => pin_leR_iff.2 (h v hv (pin_leR_iff.1 h'))

theorem NRead.lend {a : A} (h : NRead w σ U U') : NRead w (.life .show a σ) U U' :=
  fun v hv h' => show_leR_iff.2 (h v hv (show_leR_iff.1 h'))

theorem NRead.cont {C P₁ : Share A K B} {e : A} (he : dead w e = true) (h : NRead w σ U U') :
    NRead w (.life (.edit C P₁) e σ) U U' := fun v hv h' =>
  (leR_dead_left_iff (dead_mono hv he)).2 (h v hv ((leR_dead_left_iff (dead_mono hv he)).1 h'))

theorem NRead.shown {m : A} (h : NRead w σ U U') : NRead w σ (.life .show m U) (.life .show m U') :=
  fun v hv h' => leR_show_iff.2 (h v hv (leR_show_iff.1 h'))

theorem NRead.nom {b : B} {kc : K} {ats : List A} {σs : List (Share A K B)}
    (hz : NomAlt.allZero (Leaf.unfoldEx b kc ats σs) = true)
    (h : NRead w σ (.variant b (Leaf.unfold b kc ats σs)) U') : NRead w σ (.nom b kc ats σs) U' :=
  fun v hv h' => h v hv ((leR_nom_right_iff hz).1 h')

theorem NRead.loan {m : A} (hl : U'.layout = U.layout) (h : NRead w σ U U') :
    NRead w σ (.life .none m U) (.life .none m U') := fun _ hv h' =>
  leR_loan_transfer hl (fun v' hv' _ h'' => h v' (hv.trans hv') h'') h'

private theorem forall₂_set_get {R : Share A K B → Share A K B → Prop} {ys Us : List (Share A K B)} {i : Nat}
    {u' : Share A K B} (hf : List.Forall₂ R ys Us) (hi : i < ys.length) (h : R ys[i] u') :
    List.Forall₂ R ys (Us.set i u') := by
  have := forall₂_set h (i := i) hf
  rwa [List.set_getElem_self] at this

theorem NRead.tuple {ys Us : List (Share A K B)} {i : Nat} {u u' : Share A K B} (hi : i < ys.length)
    (hu : Us[i]? = some u) (h : NRead w ys[i] u u') : NRead w (.tuple ys) (.tuple Us) (.tuple (Us.set i u')) :=
  fun v hv h' => by
  have hf := leR_tuple_tuple h'
  exact leR_tuple (forall₂_set_get hf hi (h v hv (forall₂_getElem hf hi hu)))

theorem NRead.con {b b' : B} {n j : Nat} {ys us : List (Share A K B)} {u u' : Share A K B} (hj : j < ys.length)
    (hu : us[j]? = some u) (h : NRead w ys[j] u u') :
    NRead w (.variant b' [(n, ys)]) (.variant b [(n, us)]) (.variant b [(n, us.set j u')]) := fun v hv h' => by
  obtain ⟨rfl, hall⟩ := leR_variant_variant (by simp) h'
  obtain ⟨a', ha', -, hf⟩ := hall _ (List.mem_singleton_self _)
  rw [List.mem_singleton] at ha'
  subst ha'
  exact leR_con (forall₂_set_get hf hj (h v hv (forall₂_getElem hf hj hu)))

private theorem snd_eq_of_nodup {k : Nat} {s₁ s₂ : List (Share A K B)} :
    ∀ {alts : List (Nat × List (Share A K B))}, (alts.map Prod.fst).Nodup → (k, s₁) ∈ alts → (k, s₂) ∈ alts →
      s₁ = s₂
  | [], _, h₁, _ => by simp at h₁
  | x :: xs, hn, h₁, h₂ => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h₁ with e₁ | t₁ <;> rcases List.mem_cons.1 h₂ with e₂ | t₂
    · rw [← e₂] at e₁; cases e₁; rfl
    · subst e₁; exact (hn.1 (List.mem_map.2 ⟨_, t₂, rfl⟩)).elim
    · subst e₂; exact (hn.1 (List.mem_map.2 ⟨_, t₁, rfl⟩)).elim
    · exact snd_eq_of_nodup hn.2 t₁ t₂

/-- The cell: a one-alternative witness of tag `k` below a variant with distinct tags is below its tag-`k`
    alternative. -/
theorem NRead.here {b b' : B} {k : Nat} {xs σs : List (Share A K B)} {alts : List (Nat × List (Share A K B))}
    (hn : (alts.map Prod.fst).Nodup) (hm : (k, σs) ∈ alts) :
    NRead w (.variant b' [(k, xs)]) (.variant b alts) (.variant b [(k, σs)]) := fun v hv h' => by
  obtain ⟨rfl, hall⟩ := leR_variant_variant (by simp) h'
  obtain ⟨a', ha', e', hf⟩ := hall _ (List.mem_singleton_self _)
  obtain ⟨k', s'⟩ := a'
  simp only at e' hf
  subst e'
  rw [snd_eq_of_nodup hn ha' hm] at hf
  exact leR_con hf

theorem NRead.ptr {b b' : B} {y u u' : Share A K B} (hp : u'.pinOf = u.pinOf) (hh : ∀ d, u'.hollow d = u.hollow d)
    (hl : u'.layout = u.layout) (h : NRead w y u u') : NRead w (.ptr b' y) (.ptr b u) (.ptr b u') :=
  fun v hv h' => leR_iff.2 fun t ht => by
  have m := leR_iff.1 h' t ht
  simp only [Share.hdR] at m ⊢
  unfold Head.MatchR at m ⊢
  rcases m with ⟨hh', hL⟩ | m
  · left
    simp only [Head.hollow, Head.layout] at hh' hL ⊢
    rw [hp, hh, hl]; exact ⟨hh', hL⟩
  · right
    simp only [Head.MatchS] at m ⊢
    obtain ⟨e, hpn, m⟩ := m
    refine ⟨e, by rw [hp]; exact hpn, ?_⟩
    rcases m with m | ⟨hk, hho, hL⟩
    · exact .inl (h t (hv.trans ht) m)
    · exact .inr ⟨hk, by rw [hh]; exact hho, by rw [hl]; exact hL⟩

/-- `NRead.rd`: through a read node, with no condition on the atoms. -/
theorem NRead.rd {x : Share A K B} {a a' : A} {L L' : Layout B} (h : NRead w x U U') :
    NRead w (.life (.read x) a (.none L)) (.life (.read U) a' (.none L')) (.life (.read U') a' (.none L')) :=
  fun v hv h' => leR_iff.2 fun t ht => by
  have m := leR_iff.1 h' t ht
  cases ha' : dead t a'
  · cases ha : dead t a
    · simp only [Share.hdR, ha, ha', Bool.false_eq_true, ↓reduceIte, Access.headR, Access.head, Head.MatchR,
        Head.MatchS, Head.hollow, false_and, false_or] at m ⊢
      exact ⟨m.1, h t (hv.trans ht) m.2⟩
    · simp [Share.hdR, ha, ha', Head.MatchR, Head.MatchS, Head.hollow] at m
  · simpa [Share.hdR, ha'] using m

/-- `NRead.editL`: through a live key or owner node, the link of the two atoms in place of a spine-free
    continuation. -/
theorem NRead.editL {C C_U C_U' P₁ P_U κ κ_U : Share A K B} {a a' : A}
    (hL : ∀ u, w ≤ u → dead u a = true → dead u a' = true) (h : NRead w C C_U C_U') :
    NRead w (.life (.edit C P₁) a κ) (.life (.edit C_U P_U) a' κ_U) (.life (.edit C_U' P_U) a' κ_U) :=
  fun v hv h' => leR_iff.2 fun t ht => by
  have m := leR_iff.1 h' t ht
  rw [Share.hdR_life (π := .edit C_U P_U) (a := a') (by simp)] at m
  rw [Share.hdR_life (π := .edit C_U' P_U) (a := a') (by simp)]
  cases ha' : dead t a'
  · simp only [ha', Bool.false_eq_true, ↓reduceIte, Access.headR] at m ⊢
    split_ifs at m ⊢ with hκU
    · rw [Share.hdR_life (by simp)] at m ⊢
      cases ha : dead t a
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, Access.headR] at m ⊢
        split_ifs at m ⊢
        · simp only [Head.MatchR, Head.MatchS, Head.hollow, Bool.false_eq_true, false_and, false_or] at m ⊢
          exact ⟨m.1, h t (hv.trans ht) m.2.1, m.2.2⟩
        · simpa [Head.MatchR, Head.MatchS, Head.hollow, Head.layout] using m
      · rw [hL t (hv.trans ht) ha] at ha'; cases ha'
    · exact m
  · simp only [ha', ↓reduceIte] at m ⊢
    exact m

end Read

section Ends

variable {A K B : Type} [Leaf K B]

/-- `Share.NarrowAt` with the read node and the edit node as steps of their own (`NarrowAt.shr` is `box` then `rd`,
    `NarrowAt.edit` is `box` then `owner`). -/
inductive Share.NarrowAtE : Share A K B → List NStep → Nat → Share A K B → Prop
  | here {b : B} {alts : List (Nat × List (Share A K B))} {k : Nat} {σs : List (Share A K B)} :
      (k, σs) ∈ alts → NarrowAtE (.variant b alts) [] k (.variant b [(k, σs)])
  | nom {b : B} {kc : K} {ats : List A} {σs : List (Share A K B)} {p : List NStep} {k : Nat} {U' : Share A K B} :
      NomAlt.allZero (Leaf.unfoldEx b kc ats σs) = true →
      NarrowAtE (.variant b (Leaf.unfold b kc ats σs)) p k U' → NarrowAtE (.nom b kc ats σs) p k U'
  | field {σs : List (Share A K B)} {i : Nat} {p : List NStep} {k : Nat} {σ' : Share A K B} (h : i < σs.length) :
      NarrowAtE σs[i] p k σ' → NarrowAtE (.tuple σs) (.field i :: p) k (.tuple (σs.set i σ'))
  | cfield {b : B} {n : Nat} {σs : List (Share A K B)} {i : Nat} {p : List NStep} {k : Nat} {σ' : Share A K B}
      (h : i < σs.length) :
      NarrowAtE σs[i] p k σ' → NarrowAtE (.variant b [(n, σs)]) (.cfield n i :: p) k (.variant b [(n, σs.set i σ')])
  | box {b : B} {τ : Share A K B} {p : List NStep} {k : Nat} {τ' : Share A K B} :
      NarrowAtE τ p k τ' → NarrowAtE (.ptr b τ) (.box :: p) k (.ptr b τ')
  | rd {T : Share A K B} {a : A} {L : Layout B} {p : List NStep} {k : Nat} {T' : Share A K B} :
      NarrowAtE T p k T' → NarrowAtE (.life (.read T) a (.none L)) p k (.life (.read T') a (.none L))
  | ended {m : A} {σ : Share A K B} {p : List NStep} {k : Nat} {σ' : Share A K B} :
      NarrowAtE σ p k σ' → NarrowAtE (.life .none m σ) p k (.life .none m σ')
  | shown {m : A} {σ : Share A K B} {p : List NStep} {k : Nat} {σ' : Share A K B} :
      NarrowAtE σ p k σ' → NarrowAtE (.life .show m σ) p k (.life .show m σ')
  | owner {C P κ : Share A K B} {a : A} {p : List NStep} {k : Nat} {C' : Share A K B} :
      NarrowAtE C p k C' → NarrowAtE (.life (.edit C P) a κ) p k (.life (.edit C' P) a κ)

theorem Share.NarrowAt.toE {U U' : Share A K B} {p : List NStep} {k : Nat} (h : U.NarrowAt p k U') :
    U.NarrowAtE p k U' := by
  induction h with
  | here h => exact .here h
  | nom hz _ ih => exact .nom hz ih
  | field h _ ih => exact .field h ih
  | cfield h _ ih => exact .cfield h ih
  | box _ ih => exact .box ih
  | shr _ ih => exact .box (.rd ih)
  | edit _ ih => exact .box (.owner ih)
  | ended _ ih => exact .ended ih
  | shown _ ih => exact .shown ih
  | owner _ ih => exact .owner ih

theorem Share.NarrowAtE.pinOf_eq {U U' : Share A K B} {p : List NStep} {k : Nat} (h : U.NarrowAtE p k U') :
    U'.pinOf = U.pinOf := by
  induction h with
  | nom _ _ ih => simpa [Share.pinOf] using ih
  | _ => rfl

theorem Share.NarrowAtE.hollow_eq {U U' : Share A K B} {p : List NStep} {k : Nat} (h : U.NarrowAtE p k U')
    (d : A → Bool) : U'.hollow d = U.hollow d := by
  induction h with
  | here => simp [Share.hollow]
  | nom _ _ ih => simpa [Share.hollow] using ih
  | field => simp [Share.hollow]
  | cfield => simp [Share.hollow]
  | box h' ih => simp [Share.hollow, ih, h'.pinOf_eq]
  | rd => simp [Share.hollow]
  | ended _ ih => simp [Share.hollow, ih]
  | shown _ ih => simp [Share.hollow, ih]
  | owner => simp [Share.hollow]

theorem Share.NarrowAtE.layout_eq {U U' : Share A K B} {p : List NStep} {k : Nat} (h : U.NarrowAtE p k U') :
    U'.layout = U.layout := by
  induction h with
  | here => rfl
  | nom _ _ ih => simpa [Share.layout] using ih
  | @field σs i p k σ' hi _ ih =>
    simp only [Share.layout, Share.layouts_eq, List.map_set, ih]
    rw [← List.getElem_map Share.layout (h := by simpa using hi), List.set_getElem_self]
  | cfield => rfl
  | box _ ih => simp [Share.layout, ih]
  | rd => rfl
  | ended _ ih => simp [Share.layout, ih]
  | shown _ ih => simp [Share.layout, ih]
  | owner => rfl

/-- `EndsAt N Lk x U p k`, the record of the look: the walk on the witness `x` against the bound `U` along `p` to a
    one-alternative witness of tag `k`; `N` the dead witness owners crossed (`cont`), `Lk` the links of the live
    key / owner atoms crossed. No claim step. -/
inductive EndsAt (N : A → Prop) (Lk : A → A → Prop) : Share A K B → Share A K B → List NStep → Nat → Prop
  | pin {y : Nat} {σ U : Share A K B} {p : List NStep} {k : Nat} :
      EndsAt N Lk σ U p k → EndsAt N Lk (.pin y σ) U p k
  | lend {s : A} {σ U : Share A K B} {p : List NStep} {k : Nat} :
      EndsAt N Lk σ U p k → EndsAt N Lk (.life .show s σ) U p k
  | cont {C P σ U : Share A K B} {e : A} {p : List NStep} {k : Nat} :
      N e → EndsAt N Lk σ U p k → EndsAt N Lk (.life (.edit C P) e σ) U p k
  | nom {x : Share A K B} {b : B} {kc : K} {ats : List A} {σs : List (Share A K B)} {p : List NStep} {k : Nat} :
      NomAlt.allZero (Leaf.unfoldEx b kc ats σs) = true →
      EndsAt N Lk x (.variant b (Leaf.unfold b kc ats σs)) p k → EndsAt N Lk x (.nom b kc ats σs) p k
  | ended {x : Share A K B} {m : A} {σ : Share A K B} {p : List NStep} {k : Nat} :
      EndsAt N Lk x σ p k → EndsAt N Lk x (.life .none m σ) p k
  | shown {x : Share A K B} {m : A} {σ : Share A K B} {p : List NStep} {k : Nat} :
      EndsAt N Lk x σ p k → EndsAt N Lk x (.life .show m σ) p k
  | here {b b' : B} {k : Nat} {xs : List (Share A K B)} {alts : List (Nat × List (Share A K B))} :
      (alts.map Prod.fst).Nodup → EndsAt N Lk (.variant b' [(k, xs)]) (.variant b alts) [] k
  | field {xs σs : List (Share A K B)} {i : Nat} {p : List NStep} {k : Nat} (hi : i < σs.length)
      (hx : i < xs.length) : EndsAt N Lk xs[i] σs[i] p k → EndsAt N Lk (.tuple xs) (.tuple σs) (.field i :: p) k
  | cfield {b b' : B} {n : Nat} {xs σs : List (Share A K B)} {i : Nat} {p : List NStep} {k : Nat}
      (hi : i < σs.length) (hx : i < xs.length) : EndsAt N Lk xs[i] σs[i] p k →
        EndsAt N Lk (.variant b' [(n, xs)]) (.variant b [(n, σs)]) (.cfield n i :: p) k
  | box {b b' : B} {y τ : Share A K B} {p : List NStep} {k : Nat} :
      EndsAt N Lk y τ p k → EndsAt N Lk (.ptr b' y) (.ptr b τ) (.box :: p) k
  | rd {ρ T : Share A K B} {a a' : A} {L L' : Layout B} {p : List NStep} {k : Nat} :
      EndsAt N Lk ρ T p k → EndsAt N Lk (.life (.read ρ) a (.none L)) (.life (.read T) a' (.none L')) p k
  | owner {X P₀ κ C P κ_U : Share A K B} {e a : A} {p : List NStep} {k : Nat} :
      Lk e a → EndsAt N Lk X C p k → EndsAt N Lk (.life (.edit X P₀) e κ) (.life (.edit C P) a κ_U) p k

end Ends

section Narrow

variable {W A K B : Type} [Worlds W A] [Leaf K B] [LeafLe W K] {w : W}

theorem narrowRE {N : A → Prop} {Lk : A → A → Prop} (hN : ∀ e, N e → dead w e = true)
    (hLk : ∀ e e', Lk e e' → ∀ u, w ≤ u → dead u e = true → dead u e' = true) {x U : Share A K B}
    {p : List NStep} {k : Nat} (hE : EndsAt N Lk x U p k) : ∀ {U'}, U.NarrowAtE p k U' → NRead w x U U' := by
  induction hE with
  | pin _ ih => exact fun hA => (ih hA).pin
  | lend _ ih => exact fun hA => (ih hA).lend
  | cont he _ ih => exact fun hA => (ih hA).cont (hN _ he)
  | nom hz _ ih => intro U' hA; cases hA with | nom _ h' => exact NRead.nom hz (ih h')
  | ended _ ih => intro U' hA; cases hA with | ended h' => exact NRead.loan h'.layout_eq (ih h')
  | shown _ ih => intro U' hA; cases hA with | shown h' => exact NRead.shown (ih h')
  | here hn => intro U' hA; cases hA with | here hm => exact NRead.here hn hm
  | field hi hx _ ih =>
    intro U' hA
    cases hA with
    | field _ h' => exact NRead.tuple hx (List.getElem?_eq_getElem hi) (ih h')
  | cfield hi hx _ ih =>
    intro U' hA
    cases hA with
    | cfield _ h' => exact NRead.con hx (List.getElem?_eq_getElem hi) (ih h')
  | box _ ih =>
    intro U' hA
    cases hA with
    | box h' => exact NRead.ptr h'.pinOf_eq h'.hollow_eq h'.layout_eq (ih h')
  | rd _ ih => intro U' hA; cases hA with | rd h' => exact NRead.rd (ih h')
  | owner hl _ ih => intro U' hA; cases hA with | owner h' => exact NRead.editL (hLk _ _ hl) (ih h')

/-- `narrowR`: the record of the look and the bound's narrowing give the reader's narrowing. -/
theorem narrowR {N : A → Prop} {Lk : A → A → Prop} (hN : ∀ e, N e → dead w e = true)
    (hLk : ∀ e e', Lk e e' → ∀ u, w ≤ u → dead u e = true → dead u e' = true) {x U U' : Share A K B}
    {p : List NStep} {k : Nat} (hE : EndsAt N Lk x U p k) (hA : U.NarrowAt p k U') : NRead w x U U' :=
  narrowRE hN hLk hE hA.toE

end Narrow

section EndsEr

variable {A K B : Type} [Leaf K B] {N : A → Prop} {Lk : A → A → Prop}

def Share.unshow : Share A K B → Share A K B
  | .life .show _ σ => σ.unshow
  | σ => σ

theorem Share.unshow_er : ∀ x : Share A K B, x.unshow.er = x.er
  | .life .show _ σ => by simp [Share.unshow, Share.unshow_er σ]
  | .life (.edit _ _) _ _ | .life .none _ _ | .life (.read _) _ _ => rfl
  | .tuple _ | .variant _ _ | .ptr _ _ | .pin _ _ | .val _ | .empty _ | .none _ | .nom .. | .fn .. | .ex _ _ => rfl

theorem Share.unshow_not_show : ∀ (x : Share A K B) (s : A) (Y : Share A K B), x.unshow ≠ .life .show s Y
  | .life .show _ σ, s, Y => by simpa [Share.unshow] using Share.unshow_not_show σ s Y
  | .life (.edit _ _) _ _, _, _ | .life .none _ _, _, _ | .life (.read _) _ _, _, _ => by simp [Share.unshow]
  | .tuple _, _, _ | .variant _ _, _, _ | .ptr _ _, _, _ | .pin _ _, _, _ | .val _, _, _ | .empty _, _, _
  | .none _, _, _ | .nom .., _, _ | .fn .., _, _ | .ex _ _, _, _ => by simp [Share.unshow]

theorem EndsAt.of_unshow {U : Share A K B} {p : List NStep} {k : Nat} :
    ∀ x : Share A K B, EndsAt N Lk x.unshow U p k → EndsAt N Lk x U p k
  | .life .show _ σ, h => .lend (EndsAt.of_unshow σ (by simpa [Share.unshow] using h))
  | .life (.edit _ _) _ _, h | .life .none _ _, h | .life (.read _) _ _, h => h
  | .tuple _, h | .variant _ _, h | .ptr _ _, h | .pin _ _, h | .val _, h | .empty _, h | .none _, h
  | .nom .., h | .fn .., h | .ex _ _, h => h

theorem Share.er_inv_self {X Y : Share A K B} (hn : ∀ s Z, X ≠ .life .show s Z)
    (hY : ∀ s Z, Y ≠ .life .show s Z) (hfix : Y.er = Y)
    (hk : (∃ b σ, Y = .ptr b σ ∧ ∀ x τ, σ ≠ .pin x τ) ∨ (∃ T a σ, Y = .life (.read T) a σ))
    (h : X.er = Y) : X = Y := by
  rcases hk with ⟨b, σ, rfl, hp⟩ | ⟨T, a, σ, rfl⟩
  · cases X with
    | life k a Z => cases k <;> simp_all
    | ptr b' Z =>
      cases Z with
      | pin x Z' => simp at h; exact (hp _ _ h.2.symm).elim
      | _ => simpa [Share.er] using h
    | ex _ Z => cases Z <;> simp_all [Share.er]
    | _ => simp_all
  · cases X with
    | life k a' Z =>
      cases k with
      | «show» => exact (hn a' Z rfl).elim
      | _ => simp_all
    | ptr b' Z => cases Z <;> simp_all [Share.er]
    | ex _ Z => cases Z <;> simp_all [Share.er]
    | _ => simp_all

/-- `EndsAt.er`: the record is blind to lenders of the witness. -/
theorem EndsAt.er {x U : Share A K B} {p : List NStep} {k : Nat} (hE : EndsAt N Lk x U p k) :
    ∀ {x' : Share A K B}, x.er = x'.er → EndsAt N Lk x' U p k := by
  induction hE with
  | pin _ ih =>
    intro x' he
    refine EndsAt.of_unshow x' ?_
    replace he := (Share.unshow_er x').trans he.symm
    obtain ⟨X', e, hX⟩ := Share.er_inv_pin (Share.unshow_not_show x') (by simpa using he)
    rw [e]; exact .pin (ih hX.symm)
  | lend _ ih => intro x' he; exact ih (by simpa using he)
  | cont hN' _ ih =>
    intro x' he
    refine EndsAt.of_unshow x' ?_
    replace he := (Share.unshow_er x').trans he.symm
    obtain ⟨C', κ', e, -, hκ⟩ := Share.er_inv_edit (Share.unshow_not_show x') (by simpa using he)
    rw [e]; exact .cont hN' (ih hκ.symm)
  | nom hz _ ih => intro x' he; exact .nom hz (ih he)
  | ended _ ih => intro x' he; exact .ended (ih he)
  | shown _ ih => intro x' he; exact .shown (ih he)
  | here hn =>
    intro x' he
    refine EndsAt.of_unshow x' ?_
    replace he := (Share.unshow_er x').trans he.symm
    obtain ⟨alts', e, hm⟩ := Share.er_inv_variant (Share.unshow_not_show x') (by simpa using he)
    rw [e]
    cases alts' with
    | nil => simp at hm
    | cons a rest =>
      cases rest with
      | cons _ _ => simp at hm
      | nil =>
        obtain ⟨k', ys⟩ := a
        simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hm
        rw [hm.1]; exact .here hn
  | @field xs σs i p k hi hx _ ih =>
    intro x' he
    refine EndsAt.of_unshow x' ?_
    replace he := (Share.unshow_er x').trans he.symm
    obtain ⟨Xs, e, hm⟩ := Share.er_inv_tuple (Share.unshow_not_show x') (by simpa using he)
    rw [e]
    have hl : Xs.length = xs.length := by simpa using congrArg List.length hm
    refine .field hi (hl ▸ hx) (ih ?_)
    have := congrArg (fun l => l[i]?) hm
    simp only [List.getElem?_map, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem (hl ▸ hx)] at this
    simpa using this.symm
  | @cfield b b' n xs σs i p k hi hx _ ih =>
    intro x' he
    refine EndsAt.of_unshow x' ?_
    replace he := (Share.unshow_er x').trans he.symm
    obtain ⟨alts', e, hm⟩ := Share.er_inv_variant (Share.unshow_not_show x') (by simpa using he)
    rw [e]
    cases alts' with
    | nil => simp at hm
    | cons a rest =>
      cases rest with
      | cons _ _ => simp at hm
      | nil =>
        obtain ⟨n', Xs⟩ := a
        simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hm
        obtain ⟨rfl, hm⟩ := hm
        have hl : Xs.length = xs.length := by simpa using congrArg List.length hm
        refine .cfield hi (hl ▸ hx) (ih ?_)
        have := congrArg (fun l => l[i]?) hm
        simp only [List.getElem?_map, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem (hl ▸ hx)] at this
        simpa using this.symm
  | @box b b' y τ p k hy ih =>
    intro x' he
    refine EndsAt.of_unshow x' ?_
    replace he := (Share.unshow_er x').trans he.symm
    by_cases hp : ∃ z Y, y = .pin z Y
    · obtain ⟨z, Y, rfl⟩ := hp
      obtain ⟨X', e, hX⟩ := Share.er_inv_ptrPin (Share.unshow_not_show x') (by simpa using he)
      rw [e]; exact .box (ih (by simp [hX]))
    · have hp' : ∀ z Y, y ≠ .pin z Y := fun z Y e => hp ⟨z, Y, e⟩
      have e := Share.er_inv_self (Share.unshow_not_show x') (fun s Z e => by cases e)
        (Share.er_ptr hp') (.inl ⟨b', y, rfl, hp'⟩) (by rw [he, Share.er_ptr hp'])
      rw [e]; exact .box hy
  | @rd ρ T a a' L L' p k hρ ih =>
    intro x' he
    refine EndsAt.of_unshow x' ?_
    replace he := (Share.unshow_er x').trans he.symm
    have e := Share.er_inv_self (Share.unshow_not_show x') (fun s Z e => by cases e) Share.er_read
      (.inr ⟨ρ, a, _, rfl⟩) (by rw [he, Share.er_read])
    rw [e]; exact .rd hρ
  | owner hl _ ih =>
    intro x' he
    refine EndsAt.of_unshow x' ?_
    replace he := (Share.unshow_er x').trans he.symm
    obtain ⟨C', κ', e, hC, -⟩ := Share.er_inv_edit (Share.unshow_not_show x') (by simpa using he)
    rw [e]; exact .owner hl (ih hC.symm)

end EndsEr

namespace ResCore

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] {f : Bool} {L : Slot → (Share CAtom K B × Loc) → Prop}
  {D : Atom → Prop} {N : CAtom → Prop} {Lk : CAtom → CAtom → Prop}

/-- `EndsAt.res`: the record survives an unfolding of the witness (no claim lies on the recorded path). -/
theorem EndsAt.res {x U : Share CAtom K B} {p : List NStep} {k : Nat} (hE : EndsAt N Lk x U p k) :
    ∀ {ℓ : Loc} {x' : Share CAtom K B}, ResF f L D (x, ℓ) x' → EndsAt N Lk x' U p k := by
  induction hE with
  | pin _ ih =>
    intro ℓ x' hR
    obtain ⟨ρ, rfl, h⟩ := ResF.inv_pin hR
    exact .pin (ih h)
  | lend _ ih =>
    intro ℓ x' hR
    obtain ⟨ρ, rfl, h⟩ := ResF.inv_show hR
    exact .lend (ih h)
  | cont hN' hσ ih =>
    intro ℓ x' hR
    rcases ResF.inv_edit hR with rfl | ⟨R_C, rfl, -⟩ | ⟨R_C, R_σ, rfl, -, -, h⟩
    · exact .cont hN' hσ
    · exact .cont hN' hσ
    · exact .cont hN' (ih h)
  | nom hz _ ih => intro ℓ x' hR; exact .nom hz (ih hR)
  | ended _ ih => intro ℓ x' hR; exact .ended (ih hR)
  | shown _ ih => intro ℓ x' hR; exact .shown (ih hR)
  | here hn =>
    intro ℓ x' hR
    obtain ⟨ρs, rfl, -, -⟩ := ResF.inv_con hR
    exact .here hn
  | field hi hx _ ih =>
    intro ℓ x' hR
    obtain ⟨ρs, rfl, hl, h⟩ := ResF.inv_tuple hR
    exact .field hi (hl ▸ hx) (ih (h _ hx (hl ▸ hx)))
  | cfield hi hx _ ih =>
    intro ℓ x' hR
    obtain ⟨ρs, rfl, hl, h⟩ := ResF.inv_con hR
    exact .cfield hi (hl ▸ hx) (ih (h _ hx (hl ▸ hx)))
  | box hy ih =>
    intro ℓ x' hR
    rcases ResF.inv_ptr hR with rfl | ⟨z, X, ℓ', ρ, rfl, hz, rfl, h⟩
    · exact .box hy
    · exact .box (ih (ResF.pin h))
  | rd hρ ih =>
    intro ℓ x' hR
    rcases ResF.inv_read hR with rfl | ⟨ρ', L₀, -, e, rfl, h⟩
    · exact .rd hρ
    · cases e; exact .rd (ih h)
  | owner hl hX ih =>
    intro ℓ x' hR
    rcases ResF.inv_edit hR with rfl | ⟨R_C, rfl, h⟩ | ⟨R_C, R_σ, rfl, -, h, -⟩
    · exact .owner hl hX
    · exact .owner hl (ih h)
    · exact .owner hl (ih h)

end ResCore

end BorrowCheck.BL

namespace BorrowCheck.BL.RawI

open Iris

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B]

/-- READS-REACH at a nested read node (L2's NEST): the reads to the shared reference's cell, the pointer it
    holds, and the nested level's `Reach` compose by `Reach.box` (L4). -/
theorem ReadsPLG.reach_nest {S : Mem.St GF} {ℓ ℓ' ℓk : Loc} {U : Share CAtom K B} {ss : List SStepG} {w : Val}
    {b : B} {L : Layout B} {p₂ : List NStep} (h : ReadsPLG S ℓ U ss w) (hp : Mem.IsPtr (GF := GF) w b ℓ' L)
    (h₂ : Reach S ℓ' p₂ ℓk) : Reach S ℓ (SStepG.flatL ss ++ .box :: p₂) ℓk := by
  obtain ⟨ℓm, hr, hw⟩ := h.reach
  exact Reach.append hr (.box hw hp h₂)

end BorrowCheck.BL.RawI
