module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.MoveRoot

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Merging pending roots into a tuple or an ADT (`Op-Tuple`, `Op-Cons`)

The pending roots `v_0, …, v_{n-1}` (top: `v_{n-1}`) with PL blocks `φs` become the
fields of one new pending root; its fresh PL block holds the PL tuple (or ADT) of
the PL values of the merged blocks, which are removed. -/

variable {D : BC.DeclCtx}

/-- The heap with the pending blocks `φs` holding `vs_l`. -/
def updAll (H : Heap) : List BlockId → List Value → Heap
  | φ :: φs, v :: vs => updAll (H.update φ (.value v)) φs vs
  | _, _ => H

/-- The pending PL bindings of `φs`, the last one on top. -/
def pendEnv (tmp : String) (φs : List BlockId) : Env :=
  (φs.map (EnvElem.binding tmp)).reverse

/-! ## The pending heap -/

theorem updAll_lookup_not {H : Heap} {φs : List BlockId} {vs : List Value} {i : BlockId}
    (hi : i ∉ φs) : (updAll H φs vs).lookup i = H.lookup i := by
  induction φs generalizing H vs with
  | nil => rfl
  | cons φ' φs ih =>
      cases vs with
      | nil => rfl
      | cons v' vs =>
          change (updAll (H.update φ' (.value v')) φs vs).lookup i = _
          rw [ih (fun hm => hi (List.mem_cons_of_mem _ hm)),
            Heap.lookup_update_ne _ _ (fun he => hi (by rw [he]; exact List.mem_cons_self ..))]

theorem updAll_lookup {H : Heap} {φs : List BlockId} {vs : List Value} (hnd : φs.Nodup)
    (hlen : φs.length = vs.length) {k : Nat} (hk : k < φs.length) :
    (updAll H φs vs).lookup φs[k] = some (.value (vs[k]'(hlen ▸ hk))) := by
  induction φs generalizing H vs k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons φ' φs ih =>
      cases vs with
      | nil => cases hlen
      | cons v' vs =>
          change (updAll (H.update φ' (.value v')) φs vs).lookup _ = _
          cases k with
          | zero =>
              simp only [List.getElem_cons_zero]
              rw [updAll_lookup_not (List.nodup_cons.mp hnd).1, Heap.lookup_update_self]
          | succ k =>
              simp only [List.getElem_cons_succ]
              exact ih (List.nodup_cons.mp hnd).2 (Nat.succ.inj hlen) (Nat.lt_of_succ_lt_succ hk)

theorem mem_dom_updAll {H : Heap} {φs : List BlockId} {vs : List Value}
    (hlen : φs.length = vs.length) {i : BlockId} :
    i ∈ (updAll H φs vs).dom ↔ i ∈ H.dom ∨ i ∈ φs := by
  induction φs generalizing H vs with
  | nil => simp [updAll]
  | cons φ' φs ih =>
      cases vs with
      | nil => cases hlen
      | cons v' vs =>
          change i ∈ (updAll (H.update φ' (.value v')) φs vs).dom ↔ _
          rw [ih (Nat.succ.inj hlen), Heap.mem_dom_update, List.mem_cons]
          tauto

/-! ## Reads of the pending roots -/

theorem EnvRead.namedList {tmp : String} {Ω : LLBC.Env} :
    ∀ {L : List LLBC.Value} {j : Nat} {X : LLBC.PathElems} {x : LLBC.Value},
      LLBC.EnvRead (consNamedList tmp L Ω) ⟨j, X⟩ x ↔
        (∃ hj : j < L.length, LLBC.Read L[j] X x) ∨
          (L.length ≤ j ∧ LLBC.EnvRead Ω ⟨j - L.length, X⟩ x)
  | [], j, X, x => by simp [consNamedList]
  | v :: L, 0, X, x => by
      change LLBC.EnvRead ((consNamedList tmp L Ω).cons (.named tmp) v) ⟨0, X⟩ x ↔ _
      rw [EnvRead.cons_zero]
      simp
  | v :: L, j + 1, X, x => by
      change LLBC.EnvRead ((consNamedList tmp L Ω).cons (.named tmp) v) ⟨j + 1, X⟩ x ↔ _
      rw [EnvRead.cons_succ, EnvRead.namedList]
      simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ,
        Nat.add_le_add_iff_right, Nat.add_sub_add_right]

theorem consNamedList_elems (tmp : String) (L : List LLBC.Value) (Ω : LLBC.Env) :
    (consNamedList tmp L Ω).elems = L.map (LLBC.EnvElem.binding (.named tmp)) ++ Ω.elems := by
  induction L with
  | nil => rfl
  | cons v L ih =>
      change LLBC.EnvElem.binding (.named tmp) v :: (consNamedList tmp L Ω).elems = _
      rw [ih]
      rfl

theorem consNamedList_get {tmp : String} {Ω : LLBC.Env} {L : List LLBC.Value} {j : Nat}
    (hj : j < L.length) :
    (consNamedList tmp L Ω).elems[j]? = some (.binding (.named tmp) L[j]) := by
  rw [consNamedList_elems, List.getElem?_append_left (by simpa using hj)]
  simp [hj]

/-- A pending PL block matched with its pending LLBC root. -/
theorem MatchedBinder.pending {tmp : String} {Ω_l : Env} {Ω : LLBC.Env} :
    ∀ {P : List BlockId} {L : List LLBC.Value}, P.length = L.length → ∀ {j : Nat}
      (hj : j < P.length), MatchedBinder tmp P[j] (P.map (EnvElem.binding tmp) ++ Ω_l)
        (L.map (LLBC.EnvElem.binding (.named tmp)) ++ Ω.elems) j
  | [], _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | φ :: P, v :: L, hlen, 0, _ => .here rfl rfl rfl
  | φ :: P, v :: L, hlen, j + 1, hj =>
      .binder rfl rfl (MatchedBinder.pending (Nat.succ.inj hlen) (Nat.lt_of_succ_lt_succ hj)) rfl
  | _ :: _, [], hlen, _, _ => by cases hlen

/-- A matched binder below the pending roots. -/
theorem MatchedBinder.underPend {tmp x : String} {i : BlockId} {Ω_l : Env} {Ω : LLBC.Env} {j : Nat}
    (hm : MatchedBinder x i Ω_l Ω.elems j) :
    ∀ {P : List BlockId} {L : List LLBC.Value}, P.length = L.length →
      MatchedBinder x i (P.map (EnvElem.binding tmp) ++ Ω_l)
        (L.map (LLBC.EnvElem.binding (.named tmp)) ++ Ω.elems) (j + L.length)
  | [], [], _ => hm
  | φ :: P, v :: L, hlen => .binder rfl rfl (MatchedBinder.underPend hm (Nat.succ.inj hlen))
      (by simp [Nat.add_assoc])
  | [], _ :: _, hlen => by cases hlen
  | _ :: _, [], hlen => by cases hlen

/-- Matched binders of the environment below the pending roots. -/
theorem MatchedBinder.unbelow {tmp x : String} {i : BlockId} {Ω_l : Env} {Ω : LLBC.Env} :
    ∀ {P : List BlockId} {L : List LLBC.Value}, P.length = L.length → ∀ {j : Nat},
      MatchedBinder x i (P.map (EnvElem.binding tmp) ++ Ω_l)
        (L.map (LLBC.EnvElem.binding (.named tmp)) ++ Ω.elems) j →
      (∃ k, ∃ hk : k < P.length, i = P[k] ∧ j = k) ∨
        ∃ j', j = j' + L.length ∧ MatchedBinder x i Ω_l Ω.elems j'
  | [], [], _, j, hm => .inr ⟨j, by simp, hm⟩
  | φ :: P, v :: L, hlen, j, hm => by
      cases hm with
      | here h1 h2 hj =>
          cases h1
          subst hj
          exact .inl ⟨0, by simp, rfl, rfl⟩
      | frame h1 => cases h1
      | binder h1 h2 hm' hj =>
          cases h1
          cases h2
          subst hj
          rcases MatchedBinder.unbelow (Nat.succ.inj hlen) hm' with ⟨k, hk, hi, hj⟩ | ⟨j', hj, hm''⟩
          · exact .inl ⟨k + 1, by simpa using hk, by simpa using hi, by omega⟩
          · subst hj
            exact .inr ⟨j', by simp [Nat.add_assoc], hm''⟩
      | anon h2 => cases h2
  | [], _ :: _, hlen, _, _ => by cases hlen
  | _ :: _, [], hlen, _, _ => by cases hlen

/-! ## The merge correspondence

The old environment is `(consNamedList tmp vs.reverse Ω).cons tmp (⊥ τ)`: the
placeholder `⊥` at `0` and the pending root `vs[k]` at `n - k`. The new environment
is `Ω.cons tmp w` where the node `w` has the children `vs`. -/

/-- New path ↦ old path. -/
def mg (n : Nat) : LLBC.Path → LLBC.Path
  | ⟨0, .field k :: X⟩ => ⟨n - k, X⟩
  | ⟨0, X⟩ => ⟨0, X⟩
  | ⟨i + 1, X⟩ => ⟨i + 1 + n, X⟩

/-- Old path ↦ new path. -/
def mf (n : Nat) : LLBC.Path → LLBC.Path
  | ⟨0, X⟩ => ⟨0, X⟩
  | ⟨j + 1, X⟩ => if j < n then ⟨0, .field (n - 1 - j) :: X⟩ else ⟨j + 1 - n, X⟩

theorem mf_append (n : Nat) (x : LLBC.Path) (P : LLBC.PathElems) :
    mf n (x ++ P) = mf n x ++ P := by
  obtain ⟨j, X⟩ := x
  cases j with
  | zero => rfl
  | succ j =>
      show mf n ⟨j + 1, X ++ P⟩ = mf n ⟨j + 1, X⟩ ++ P
      by_cases h : j < n
      · simp only [mf, if_pos h]
        rfl
      · simp only [mf, if_neg h]
        rfl

theorem mg_snoc (n : Nat) {x : LLBC.Path} (hx : x ≠ ⟨0, []⟩) (e : LLBC.PathElem) :
    mg n (x ++ [e]) = mg n x ++ [e] := by
  obtain ⟨j, X⟩ := x
  cases j with
  | zero =>
      cases X with
      | nil => exact absurd rfl hx
      | cons f X =>
          cases f with
          | field k => rfl
          | deref => rfl
          | cycle => rfl
          | loan => rfl
  | succ j => rfl

/-- The old/new root agreement: equal values, or the placeholder and the node. -/
def AM (w₀ w' : LLBC.Value) : Prop :=
  w₀ = w' ∨ (∃ τ, w₀ = .bot τ) ∧ ((∃ vs', w' = .tuple vs') ∨ ∃ T c τs vs', w' = .adt T c τs vs')

theorem AM.ops : AgreeOps D AM where
  loan h hl := by
    rcases h with rfl | ⟨_, ⟨vs', rfl⟩ | ⟨T, c, τs, vs', rfl⟩⟩
    · exact hl
    · cases hl
    · cases hl
  exclusive h hl := by
    rcases h with rfl | ⟨_, ⟨vs', rfl⟩ | ⟨T, c, τs, vs', rfl⟩⟩
    · exact hl
    · cases hl
    · cases hl
  exclusiveLoan h hl := by
    rcases h with rfl | ⟨_, ⟨vs', rfl⟩ | ⟨T, c, τs, vs', rfl⟩⟩
    · exact hl
    · cases hl
    · cases hl
  shrBorrow h := by
    rcases h with rfl | ⟨_, ⟨vs', hv⟩ | ⟨T, c, τs, vs', hv⟩⟩
    · rfl
    · cases hv
    · cases hv
  box h := by
    rcases h with rfl | ⟨_, ⟨vs', hv⟩ | ⟨T, c, τs, vs', hv⟩⟩
    · exact ⟨_, rfl⟩
    · cases hv
    · cases hv
  shrLoan h hl := by
    rcases h with rfl | ⟨⟨τ, hτ⟩, _⟩
    · exact ⟨_, rfl, fun _ hc => hc⟩
    · cases hτ
  concreteCell h hc := by
    rcases h with rfl | ⟨⟨τ, rfl⟩, _⟩
    · exact hc
    · trivial

section MergeEnv

variable {Ω : LLBC.Env} {tmp : String} {vs : List LLBC.Value} {τ : BC.Value} {w : LLBC.Value}

/-- The node `w` has the children `vs`, reached by fields. -/
structure Node (w : LLBC.Value) (vs : List LLBC.Value) : Prop where
  ch : children w = vs
  cp : ∀ k, k < vs.length → childPath w k = some (.field k)
  shape : (w = .tuple vs) ∨ ∃ T c τs, w = .adt T c τs vs

theorem Node.of {vs_l : List Value} {w_l : Value}
    (h : (w = .tuple vs ∧ w_l = .tuple vs_l) ∨
      (∃ T c τs, w = .adt T c τs vs ∧ w_l = .adt T c τs vs_l)) : Node w vs := by
  rcases h with ⟨rfl, _⟩ | ⟨T, c, τs, rfl, _⟩
  · exact ⟨rfl, fun k hk => by simp [childPath, hk], .inl rfl⟩
  · exact ⟨rfl, fun k hk => by simp [childPath, hk], .inr ⟨T, c, τs, rfl⟩⟩

theorem EnvRead.mergeOld {j : Nat} {X : LLBC.PathElems} {x : LLBC.Value} :
    LLBC.EnvRead ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ)) ⟨j + 1, X⟩ x ↔
      (∃ hj : j < vs.length, LLBC.Read (vs[vs.length - 1 - j]'(by omega)) X x) ∨
        (vs.length ≤ j ∧ LLBC.EnvRead Ω ⟨j - vs.length, X⟩ x) := by
  rw [EnvRead.cons_succ, EnvRead.namedList]
  simp only [List.length_reverse, List.getElem_reverse]

theorem mf_read (hw : Node w vs) {ρ : LLBC.Path} {x : LLBC.Value}
    (hr : LLBC.EnvRead ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ)) ρ x)
    (hpos : ρ.pos ≠ 0) : LLBC.EnvRead (Ω.cons (.named tmp) w) (mf vs.length ρ) x := by
  obtain ⟨j, X⟩ := ρ
  cases j with
  | zero => exact absurd rfl hpos
  | succ j =>
      rcases EnvRead.mergeOld.mp hr with ⟨hj, hX⟩ | ⟨hj, hX⟩
      · simp only [mf, if_pos hj]
        have hk : vs.length - 1 - j < (children w).length := by rw [hw.ch]; omega
        refine EnvRead.cons_zero.mpr (read_cons hk (hw.cp _ (by omega)) ?_)
        simp only [hw.ch]
        exact hX
      · simp only [mf, if_neg (Nat.not_lt.mpr hj)]
        have he : j + 1 - vs.length = (j - vs.length) + 1 := by omega
        rw [he]
        exact EnvRead.cons_succ.mpr hX

theorem mg_read (hw : Node w vs) {ρ' : LLBC.Path} {x : LLBC.Value}
    (hr : LLBC.EnvRead (Ω.cons (.named tmp) w) ρ' x) :
    (ρ' = ⟨0, []⟩ ∧ x = w) ∨
      (ρ' ≠ ⟨0, []⟩ ∧ (mg vs.length ρ').pos ≠ 0 ∧ mf vs.length (mg vs.length ρ') = ρ' ∧
        LLBC.EnvRead ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ))
          (mg vs.length ρ') x) := by
  obtain ⟨i, X⟩ := ρ'
  cases i with
  | zero =>
      have hX := EnvRead.cons_zero.mp hr
      cases X with
      | nil => exact .inl ⟨rfl, read_nil_inv hX⟩
      | cons e X =>
          obtain ⟨k, hk, hc, hrk⟩ := read_cons_inv hX
          rw [hw.ch] at hk
          rw [hw.cp k hk] at hc
          cases hc
          simp only [hw.ch] at hrk
          refine .inr ⟨fun h => (by cases h), ?_, ?_, ?_⟩
          · change vs.length - k ≠ 0
            omega
          · change mf vs.length ⟨vs.length - k, X⟩ = _
            have he : vs.length - k = (vs.length - 1 - k) + 1 := by omega
            rw [he]
            simp only [mf, if_pos (show vs.length - 1 - k < vs.length by omega)]
            congr 3
            omega
          · change LLBC.EnvRead _ ⟨vs.length - k, X⟩ x
            have he : vs.length - k = (vs.length - 1 - k) + 1 := by omega
            rw [he]
            refine EnvRead.mergeOld.mpr (.inl ⟨by omega, ?_⟩)
            have hi : vs.length - 1 - (vs.length - 1 - k) = k := by omega
            simp only [hi]
            exact hrk
  | succ i =>
      have hX := EnvRead.cons_succ.mp hr
      refine .inr ⟨fun h => (by cases h), ?_, ?_, ?_⟩
      · change i + 1 + vs.length ≠ 0
        omega
      · change mf vs.length ⟨i + 1 + vs.length, X⟩ = _
        rw [show i + 1 + vs.length = (i + vs.length) + 1 by omega]
        simp only [mf, if_neg (show ¬ (i + vs.length < vs.length) by omega)]
        congr 1
        omega
      · change LLBC.EnvRead _ ⟨i + 1 + vs.length, X⟩ x
        rw [show i + 1 + vs.length = (i + vs.length) + 1 by omega]
        refine EnvRead.mergeOld.mpr (.inr ⟨by omega, ?_⟩)
        simp only [Nat.add_sub_cancel]
        exact hX

theorem consNamedList_bindings (L : List LLBC.Value) :
    ∀ {b : LLBC.Binder} {u : LLBC.Value}, (b, u) ∈ Ω.bindings →
      (b, u) ∈ (consNamedList tmp L Ω).bindings := by
  induction L with
  | nil => exact fun h => h
  | cons v L ih =>
      intro b u h
      change (b, u) ∈ ((consNamedList tmp L Ω).cons (.named tmp) v).bindings
      simp only [LLBC.Env.cons, LLBC.Env.bindings, List.filterMap_cons, List.mem_cons]
      exact .inr (ih h)

/-- The environment invariant after the merge. -/
theorem mergeEnvInv (hw : Node w vs)
    (henv : EnvInv D ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ)))
    (hwf : LayoutWf D w) : EnvInv D (Ω.cons (.named tmp) w) := by
  refine EnvInv.corr AM.ops (mg vs.length) henv ?_ ?_ ?_ ?_ ?_ ?_
  · intro b u hm
    simp only [LLBC.Env.cons, LLBC.Env.bindings, List.filterMap_cons, List.mem_cons,
      Prod.mk.injEq] at hm
    rcases hm with ⟨_, rfl⟩ | hm
    · exact hwf
    · refine henv.layoutWf b u ?_
      simp only [LLBC.Env.cons, LLBC.Env.bindings, List.filterMap_cons, List.mem_cons]
      exact .inr (consNamedList_bindings _ hm)
  · intro ρ' w' hr
    rcases mg_read (τ := τ) hw hr with ⟨rfl, rfl⟩ | ⟨_, _, _, hr₀⟩
    · refine ⟨.bot τ, root_read _ tmp _, .inr ⟨⟨τ, rfl⟩, ?_⟩⟩
      rcases hw.shape with hv | ⟨T, c, τs, hv⟩
      · exact .inl ⟨vs, hv⟩
      · exact .inr ⟨T, c, τs, vs, hv⟩
    · exact ⟨w', hr₀, .inl rfl⟩
  · intro ρ₁ ρ₂ w₁ w₂ hr₁ hr₂ he
    rcases mg_read (τ := τ) hw hr₁ with ⟨rfl, _⟩ | ⟨hn₁, hp₁, hf₁, _⟩
    · rcases mg_read (τ := τ) hw hr₂ with ⟨rfl, _⟩ | ⟨_, hp₂, _, _⟩
      · rfl
      · exact absurd (congrArg LLBC.Path.pos he).symm hp₂
    · rcases mg_read (τ := τ) hw hr₂ with ⟨rfl, _⟩ | ⟨_, _, hf₂, _⟩
      · exact absurd (congrArg LLBC.Path.pos he) hp₁
      · rw [← hf₁, ← hf₂, he]
  · intro ρ v_l v'_l ρ_b v_b ℓ hr hex hr₀ hag hb hlink
    have hv : v_l = v'_l := by
      rcases hag with h | ⟨_, ⟨vs', rfl⟩ | ⟨T, c, τs, vs', rfl⟩⟩
      · exact h
      · cases hex
      · cases hex
    subst hv
    obtain ⟨ℓ₁, _, _, heb⟩ := hlink.ids
    have hpos : ρ_b.pos ≠ 0 := by
      intro h0
      obtain ⟨j, X⟩ := ρ_b
      change j = 0 at h0
      subst h0
      cases (read_bot_inv (EnvRead.cons_zero.mp hb)).2
      cases heb
    exact ⟨_, _, mf_read hw hb hpos, hlink⟩
  · intro ρ v_b v'_b ρ_l v_l ℓ hr hex hr₀ hag hl hlink
    have hv : v_b = v'_b := by
      rcases hag with h | ⟨_, ⟨vs', rfl⟩ | ⟨T, c, τs, vs', rfl⟩⟩
      · exact h
      · cases hex
      · cases hex
    subst hv
    obtain ⟨ℓ₁, hel, _, _⟩ := hlink.ids
    have hpos : ρ_l.pos ≠ 0 := by
      intro h0
      obtain ⟨j, X⟩ := ρ_l
      change j = 0 at h0
      subst h0
      cases (read_bot_inv (EnvRead.cons_zero.mp hl)).2
      cases hel
    exact ⟨_, _, mf_read hw hl hpos, hlink⟩
  · intro ℓ ℓ' k hd
    induction hd with
    | borrow hread hcur hpath hex hk =>
        rcases mg_read (τ := τ) hw hread with ⟨_, rfl⟩ | ⟨_, _, _, hr₀⟩
        · rcases hw.shape with hv | ⟨T, c, τs, hv⟩
          · subst hv
            cases hcur
          · subst hv
            cases hcur
        · exact .borrow hr₀ hcur hpath hex hk
    | loan hread hcur hpath hex hk =>
        rcases mg_read (τ := τ) hw hread with ⟨_, rfl⟩ | ⟨_, _, _, hr₀⟩
        · rcases hw.shape with hv | ⟨T, c, τs, hv⟩
          · subst hv
            cases hcur
          · subst hv
            cases hcur
        · exact .loan hr₀ hcur hpath hex hk
    | trans _ _ hn ih₁ ih₂ => exact .trans ih₁ ih₂ hn

end MergeEnv

/-! ## Locations after the merge -/

/-- The pending block `φs[k]` becomes field `k` of the block `φ`. -/
def mrl (φs : List BlockId) (φ : BlockId) (q : Path) : Path :=
  if q.id_block ∈ φs then ⟨φ, .field (φs.idxOf q.id_block) :: q.projs⟩ else q

theorem mrl_not {φs : List BlockId} {φ : BlockId} {q : Path} (h : q.id_block ∉ φs) :
    mrl φs φ q = q := by
  simp only [mrl, if_neg h]

theorem mrl_pend {φs : List BlockId} {φ : BlockId} (hnd : φs.Nodup) {k : Nat}
    (hk : k < φs.length) (Y : PathElems) : mrl φs φ ⟨φs[k], Y⟩ = ⟨φ, .field k :: Y⟩ := by
  have hm : φs[k] ∈ φs := List.getElem_mem hk
  simp only [mrl, if_pos hm, hnd.idxOf_getElem k hk]

theorem mrl_append (φs : List BlockId) (φ : BlockId) (q : Path) (P : PathElems) :
    mrl φs φ (q ++ P) = mrl φs φ q ++ P := by
  by_cases h : q.id_block ∈ φs
  · have h' : (q ++ P).id_block ∈ φs := h
    simp only [mrl, if_pos h, if_pos h']
    rfl
  · have h' : (q ++ P).id_block ∉ φs := h
    simp only [mrl, if_neg h, if_neg h']

theorem mrl_cases {φs : List BlockId} {φ : BlockId} (q : Path) :
    (∃ k, ∃ hk : k < φs.length, q = ⟨φs[k], q.projs⟩ ∧
      mrl φs φ q = ⟨φ, .field k :: q.projs⟩) ∨ (q.id_block ∉ φs ∧ mrl φs φ q = q) := by
  by_cases h : q.id_block ∈ φs
  · refine .inl ⟨φs.idxOf q.id_block, List.idxOf_lt_length_of_mem h, ?_, ?_⟩
    · rw [List.getElem_idxOf]
    · simp only [mrl, if_pos h]
  · exact .inr ⟨h, mrl_not h⟩

/-- σ with the pending blocks relocated into `φ`. -/
def mrlσ (σ : IdSubst) (φs : List BlockId) (φ : BlockId) : IdSubst where
  box := σ.box
  loan ℓ := (σ.loan ℓ).map (mrl φs φ)
  box_inj := σ.box_inj

theorem mrlσ_loan {σ : IdSubst} {φs : List BlockId} {φ : BlockId} {ℓ : LLBC.LoanId} {q : Path}
    (h : (mrlσ σ φs φ).loan ℓ = some q) : ∃ q₀, σ.loan ℓ = some q₀ ∧ q = mrl φs φ q₀ := by
  obtain ⟨q₀, h₀, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨q₀, h₀, he.symm⟩

theorem pendEnv_eq (tmp : String) (φs : List BlockId) :
    pendEnv tmp φs = φs.reverse.map (EnvElem.binding tmp) := by
  simp [pendEnv, List.map_reverse]

/-- The facts of the old (pushed) state used by the merge. -/
structure MgSetup (D : BC.DeclCtx) (Ω : LLBC.Env) (tmp : String) (vs : List LLBC.Value)
    (τ : BC.Value) (w : LLBC.Value) (Ω_l : Env) (σ : IdSubst) (φ : BlockId)
    (φs : List BlockId) : Prop where
  node : Node w vs
  env : EnvInv D ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ))
  sep : Separated (.binding tmp φ :: (pendEnv tmp φs ++ Ω_l))
    ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ)) σ
  σl : ∀ m q X ℓ, Loc (.binding tmp φ :: (pendEnv tmp φs ++ Ω_l))
    ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ)) σ m q →
    LLBC.EnvRead ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ)) m X →
    loan X = some ℓ → ∃ p, σ.loan ℓ = some p
  blk : ∀ m q, Loc (.binding tmp φ :: (pendEnv tmp φs ++ Ω_l))
    ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ)) σ m q →
    q.id_block = φ → m = ⟨0, []⟩
  hlen : φs.length = vs.length
  nd : φs.Nodup
  hφ : φ ∉ φs

section MergeLoc

variable {Ω : LLBC.Env} {tmp : String} {vs : List LLBC.Value} {τ : BC.Value} {w : LLBC.Value}
  {Ω_l : Env} {σ : IdSubst} {φ : BlockId} {φs : List BlockId}

namespace MgSetup

variable (h : MgSetup D Ω tmp vs τ w Ω_l σ φ φs)
include h

theorem root_loc {q : Path}
    (hl : Loc (.binding tmp φ :: (pendEnv tmp φs ++ Ω_l))
      ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ)) σ ⟨0, []⟩ q) :
    q = ⟨φ, []⟩ :=
  h.sep.locUnique _ _ _ hl (.binder (.here rfl rfl rfl) rfl rfl)

/-- The pending root of field `k` is located at the root of `φs[k]`. -/
theorem pend_loc {k : Nat} (hk : k < φs.length) :
    Loc (.binding tmp φ :: (pendEnv tmp φs ++ Ω_l))
      ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ)) σ
      ⟨vs.length - k, []⟩ ⟨φs[k], []⟩ := by
  have hlen' : φs.reverse.length = vs.reverse.length := by simp [h.hlen]
  have hj : φs.length - 1 - k < φs.reverse.length := by simp; omega
  have hm := MatchedBinder.pending (tmp := tmp) (Ω_l := Ω_l) (Ω := Ω) hlen' hj
  rw [List.getElem_reverse] at hm
  have hidx : φs.length - 1 - (φs.length - 1 - k) = k := by omega
  simp only [hidx] at hm
  refine .binder (x := tmp) (i := (φs.length - 1 - k) + 1) ?_ ?_ rfl
  · refine .binder rfl rfl ?_ rfl
    rw [pendEnv_eq]
    rw [consNamedList_elems]
    exact hm
  · congr 1
    rw [← h.hlen]
    omega

theorem pend_not_mem {x : String} {i : BlockId} (hm : EnvElem.binding x i ∈ Ω_l) : i ∉ φs := by
  intro hi
  have hnd := h.sep.blocksDistinct
  rw [List.filterMap_cons, List.filterMap_append] at hnd
  have hnd' := (List.nodup_cons.mp hnd).2
  refine List.disjoint_of_nodup_append hnd' ?_ (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
  rw [pendEnv_eq]
  exact List.mem_filterMap.mpr ⟨.binding tmp i, by simpa using hi, rfl⟩

theorem box_not_mem {b : LLBC.BoxId} {i : BlockId} (hb : σ.box b = some i) : i ∉ φs := by
  intro hi
  refine h.sep.boxFresh b i tmp hb (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
  rw [pendEnv_eq]
  simpa using hi

theorem loc_ne_zero {m : LLBC.Path} {q : Path}
    (hl : Loc (.binding tmp φ :: (pendEnv tmp φs ++ Ω_l))
      ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ)) σ m q)
    (hm : m.pos ≠ 0) : q.id_block ≠ φ := fun he => by
  have := h.blk _ _ hl he
  subst this
  exact hm rfl

/-- Every new location is the relocation of the old location at the corresponding
    old path. -/
theorem loc_bwd {ρ' : LLBC.Path} {q : Path}
    (hl : Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) w) (mrlσ σ φs φ) ρ' q) :
    ∃ q₀, Loc (.binding tmp φ :: (pendEnv tmp φs ++ Ω_l))
      ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ)) σ (mg vs.length ρ') q₀ ∧
      q = mrl φs φ q₀ := by
  have hφ0 : mrl φs φ ⟨φ, []⟩ = ⟨φ, []⟩ := mrl_not h.hφ
  induction hl with
  | @binder ρ₀ q₀ x id_block i hm hρ hq =>
      subst hρ hq
      cases hm with
      | here h1 _ hi =>
          cases h1
          subst hi
          exact ⟨_, .binder (.here rfl rfl rfl) rfl rfl, hφ0.symm⟩
      | frame h1 => cases h1
      | @binder _ _ _ _ _ i' y id' v_r h1 h2 hm' hi =>
          cases h1
          cases h2
          subst hi
          refine ⟨⟨id_block, []⟩, .binder (x := x) (i := (i' + vs.length) + 1) ?_ ?_ rfl,
            (mrl_not (h.pend_not_mem hm'.mem)).symm⟩
          · refine .binder rfl rfl ?_ rfl
            rw [pendEnv_eq]
            rw [consNamedList_elems]
            have := MatchedBinder.underPend (tmp := tmp) hm'
              (show φs.reverse.length = vs.reverse.length by simp [h.hlen])
            simpa using this
          · change (⟨i' + 1 + vs.length, []⟩ : LLBC.Path) = _
            congr 1
            omega
      | anon h2 => cases h2
  | @loan ρ₀ q₀ x ℓ hread hloan hσ =>
      obtain ⟨q₁, hq₁, rfl⟩ := mrlσ_loan hσ
      rcases mg_read (τ := τ) h.node hread with ⟨_, rfl⟩ | ⟨_, _, _, hr₀⟩
      · rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
        · rw [hv] at hloan
          cases hloan
        · rw [hv] at hloan
          cases hloan
      · exact ⟨q₁, .loan hr₀ hloan hq₁, rfl⟩
  | @mutBorrow ρ_b ρ₂ q ℓ w' hread hσ hρ =>
      subst hρ
      obtain ⟨q₁, hq₁, rfl⟩ := mrlσ_loan hσ
      rcases mg_read (τ := τ) h.node hread with ⟨_, hw⟩ | ⟨hne, _, _, hr₀⟩
      · rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
        · rw [hv] at hw
          cases hw
        · rw [hv] at hw
          cases hw
      · rw [mg_snoc _ hne]
        exact ⟨q₁, .mutBorrow hr₀ hq₁ rfl, rfl⟩
  | @cyclicMutBorrow ρ_b ρ₂ q ℓ τ_b w' hread hσ hρ =>
      subst hρ
      obtain ⟨q₁, hq₁, rfl⟩ := mrlσ_loan hσ
      rcases mg_read (τ := τ) h.node hread with ⟨_, hw⟩ | ⟨hne, _, _, hr₀⟩
      · rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
        · rw [hv] at hw
          cases hw
        · rw [hv] at hw
          cases hw
      · rw [mg_snoc _ hne]
        exact ⟨q₁, .cyclicMutBorrow hr₀ hq₁ rfl, rfl⟩
  | @box ρ_b ρ₂ q b w' i hread hσ hρ hq =>
      subst hρ hq
      have hσ' : σ.box b = some i := hσ
      rcases mg_read (τ := τ) h.node hread with ⟨_, hw⟩ | ⟨hne, _, _, hr₀⟩
      · rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
        · rw [hv] at hw
          cases hw
        · rw [hv] at hw
          cases hw
      · rw [mg_snoc _ hne]
        exact ⟨_, .box hr₀ hσ' rfl rfl, (mrl_not (h.box_not_mem hσ')).symm⟩
  | @field ρ₁ ρ₂ q₁ q₂ u i _ hread hf hρ hq ih =>
      subst hρ hq
      obtain ⟨q₀, hq₀, rfl⟩ := ih
      rcases mg_read (τ := τ) h.node hread with ⟨rfl, rfl⟩ | ⟨hne, _, _, hr₀⟩
      · cases h.root_loc hq₀
        have hi : i < vs.length := by
          rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
          · rw [hv] at hf
            rcases hf with ⟨vs', he, hi⟩ | ⟨_, _, _, _, he, _⟩
            · cases he
              exact hi
            · cases he
          · rw [hv] at hf
            rcases hf with ⟨_, he, _⟩ | ⟨_, _, _, vs', he, hi⟩
            · cases he
            · cases he
              exact hi
        refine ⟨_, h.pend_loc (k := i) (by rw [h.hlen]; exact hi), ?_⟩
        rw [hφ0, mrl_pend h.nd]
        rfl
      · rw [mg_snoc _ hne]
        exact ⟨_, .field hq₀ hr₀ hf rfl rfl, (mrl_append _ _ _ _).symm⟩
  | @transparentLoan ρ₁ ρ₂ q₁ u _ hread ht hρ ih =>
      subst hρ
      obtain ⟨q₀, hq₀, rfl⟩ := ih
      rcases mg_read (τ := τ) h.node hread with ⟨rfl, rfl⟩ | ⟨hne, _, _, hr₀⟩
      · rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
        · rw [hv] at ht
          rcases ht with ⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩
          · cases he
          · cases he
          · cases he
        · rw [hv] at ht
          rcases ht with ⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩
          · cases he
          · cases he
          · cases he
      · rw [mg_snoc _ hne]
        exact ⟨_, .transparentLoan hq₀ hr₀ ht rfl, rfl⟩

/-- Old in-place paths away from the placeholder are new in-place paths. -/
theorem inPlace_fwd {x y : LLBC.Path} {P : PathElems}
    (hin : InPlace ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ)) x P y)
    (hx : x.pos ≠ 0) : InPlace (Ω.cons (.named tmp) w) (mf vs.length x) P (mf vs.length y) := by
  induction hin with
  | base hP hρ =>
      subst hρ
      exact .base hP rfl
  | @field a c Pi Pi' u i hread hf _ hPi ih =>
      have ih' := ih hx
      rw [mf_append] at ih'
      exact .field (mf_read h.node hread hx) hf ih' hPi
  | @transparentLoan a c Pi u hread ht _ ih =>
      have ih' := ih hx
      rw [mf_append] at ih'
      exact .transparentLoan (mf_read h.node hread hx) ht ih'
  | @mutLoan a ρ_b c Pi ℓ τ₀ w' hl hb _ ih =>
      have hpos : ρ_b.pos ≠ 0 := by
        intro h0
        obtain ⟨j, X⟩ := ρ_b
        change j = 0 at h0
        subst h0
        cases (read_bot_inv (EnvRead.cons_zero.mp hb)).2
      have ih' := ih hpos
      rw [mf_append] at ih'
      exact .mutLoan (mf_read h.node hl hx) (mf_read h.node hb hpos) ih'
  | @cyclicMutLoan a ρ_b c Pi ℓ τ₀ τ_b w' hl hb _ ih =>
      have hpos : ρ_b.pos ≠ 0 := by
        intro h0
        obtain ⟨j, X⟩ := ρ_b
        change j = 0 at h0
        subst h0
        cases (read_bot_inv (EnvRead.cons_zero.mp hb)).2
      have ih' := ih hpos
      rw [mf_append] at ih'
      exact .cyclicMutLoan (mf_read h.node hl hx) (mf_read h.node hb hpos) ih'

end MgSetup

end MergeLoc

theorem mf_pend {n k : Nat} (hk : k < n) (X : LLBC.PathElems) :
    mf n ⟨n - k, X⟩ = ⟨0, .field k :: X⟩ := by
  have he : n - k = (n - 1 - k) + 1 := by omega
  rw [he]
  simp only [mf, if_pos (show n - 1 - k < n by omega)]
  congr 3
  omega

theorem _root_.BorrowCheck.PL.HeapRead.transfer {H₁ H₂ : Heap} {q : Path} {x : Value}
    (h : HeapRead H₁ q x) (he : H₁.lookup q.id_block = H₂.lookup q.id_block) :
    HeapRead H₂ q x := by
  cases h with
  | base hq hl hr =>
      subst hq
      exact .base rfl (he ▸ hl) hr

section MergeRel

variable {Ω : LLBC.Env} {tmp : String} {vs : List LLBC.Value} {τ : BC.Value} {w : LLBC.Value}
  {Ω_l : Env} {σ : IdSubst} {φ : BlockId} {φs : List BlockId}

namespace MgSetup

variable (h : MgSetup D Ω tmp vs τ w Ω_l σ φ φs)
include h

theorem node_hasField {k : Nat} (hk : k < vs.length) : HasField w k := by
  rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
  · exact .inl ⟨vs, hv, hk⟩
  · exact .inr ⟨T, c, τs, vs, hv, hk⟩

theorem node_lt {k : Nat} (hf : HasField w k) : k < vs.length := by
  rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
  · rw [hv] at hf
    rcases hf with ⟨_, he, hk⟩ | ⟨_, _, _, _, he, _⟩
    · cases he
      exact hk
    · cases he
  · rw [hv] at hf
    rcases hf with ⟨_, he, _⟩ | ⟨_, _, _, _, he, hk⟩
    · cases he
    · cases he
      exact hk

/-- Reached new locations are reached in the old environment. -/
theorem reach_bwd {ρ' : LLBC.Path} (hr : Reach (Ω.cons (.named tmp) w) ρ') :
    Reach ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ)) (mg vs.length ρ') := by
  induction hr with
  | @root ρ₂ i x v' hget hρ =>
      subst hρ
      cases i with
      | zero => exact .root (x := tmp) (v := .bot τ) (by simp [LLBC.Env.cons]) rfl
      | succ i =>
          simp only [LLBC.Env.cons, List.getElem?_cons_succ] at hget
          refine .root (x := x) (v := v') ?_ rfl
          rw [show i + 1 + vs.length = (i + vs.length) + 1 by omega]
          change (LLBC.EnvElem.binding (.named tmp) (.bot τ) ::
            (consNamedList tmp vs.reverse Ω).elems)[i + vs.length + 1]? = _
          rw [List.getElem?_cons_succ, consNamedList_elems,
            List.getElem?_append_right (by simp)]
          simpa using hget
  | @child ρ₁ ρ₂ u x e _ hread hstep he hρ ih =>
      subst hρ
      rcases mg_read (τ := τ) h.node hread with ⟨rfl, rfl⟩ | ⟨hne, _, _, hr₀⟩
      · obtain ⟨k, hk, hc, _⟩ := read_cons_inv hstep
        rw [h.node.ch] at hk
        rw [h.node.cp k hk] at hc
        cases hc
        change Reach _ ⟨vs.length - k, []⟩
        have he' : vs.length - k = (vs.length - 1 - k) + 1 := by omega
        rw [he']
        refine .root (x := tmp) (v := vs.reverse[vs.length - 1 - k]'(by simp; omega)) ?_ rfl
        change (LLBC.EnvElem.binding (.named tmp) (.bot τ) ::
          (consNamedList tmp vs.reverse Ω).elems)[vs.length - 1 - k + 1]? = _
        rw [List.getElem?_cons_succ]
        exact consNamedList_get (by simp; omega)
      · rw [mg_snoc _ hne]
        exact .child ih hr₀ hstep he rfl
  | @mutLoan ρ₁ ρ_b ρ₂ ℓ τ₀ w' _ hread hb hρ ih =>
      subst hρ
      rcases mg_read (τ := τ) h.node hb with ⟨_, hw⟩ | ⟨hne, _, _, hb₀⟩
      · rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
        · rw [hv] at hw
          cases hw
        · rw [hv] at hw
          cases hw
      rcases mg_read (τ := τ) h.node hread with ⟨_, hw⟩ | ⟨_, _, _, hr₀⟩
      · rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
        · rw [hv] at hw
          cases hw
        · rw [hv] at hw
          cases hw
      rw [mg_snoc _ hne]
      exact .mutLoan ih hr₀ hb₀ rfl
  | @cyclicMutLoan ρ₁ ρ_b ρ₂ ℓ τ₀ τ_b w' _ hread hb hρ ih =>
      subst hρ
      rcases mg_read (τ := τ) h.node hb with ⟨_, hw⟩ | ⟨hne, _, _, hb₀⟩
      · rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
        · rw [hv] at hw
          cases hw
        · rw [hv] at hw
          cases hw
      rcases mg_read (τ := τ) h.node hread with ⟨_, hw⟩ | ⟨_, _, _, hr₀⟩
      · rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
        · rw [hv] at hw
          cases hw
        · rw [hv] at hw
          cases hw
      rw [mg_snoc _ hne]
      exact .cyclicMutLoan ih hr₀ hb₀ rfl
  | @shrBorrow ρ₁ ρ_l ρ₂ ℓ τ₀ w' _ hread hl hρ ih =>
      subst hρ
      rcases mg_read (τ := τ) h.node hl with ⟨_, hw⟩ | ⟨hne, _, _, hl₀⟩
      · rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
        · rw [hv] at hw
          cases hw
        · rw [hv] at hw
          cases hw
      rcases mg_read (τ := τ) h.node hread with ⟨_, hw⟩ | ⟨_, _, _, hr₀⟩
      · rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
        · rw [hv] at hw
          cases hw
        · rw [hv] at hw
          cases hw
      rw [mg_snoc _ hne]
      exact .shrBorrow ih hr₀ hl₀ rfl
  | @resBorrow ρ₁ ρ_l ρ₂ ℓ τ₀ τ_f w' _ hread hl hρ ih =>
      subst hρ
      rcases mg_read (τ := τ) h.node hl with ⟨_, hw⟩ | ⟨hne, _, _, hl₀⟩
      · rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
        · rw [hv] at hw
          cases hw
        · rw [hv] at hw
          cases hw
      rcases mg_read (τ := τ) h.node hread with ⟨_, hw⟩ | ⟨_, _, _, hr₀⟩
      · rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
        · rw [hv] at hw
          cases hw
        · rw [hv] at hw
          cases hw
      rw [mg_snoc _ hne]
      exact .resBorrow ih hr₀ hl₀ rfl
  | @cyclicResBorrow ρ₁ ρ_l ρ₂ ℓ τ₀ τ_f w' _ hread hl hρ ih =>
      subst hρ
      rcases mg_read (τ := τ) h.node hl with ⟨_, hw⟩ | ⟨hne, _, _, hl₀⟩
      · rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
        · rw [hv] at hw
          cases hw
        · rw [hv] at hw
          cases hw
      rcases mg_read (τ := τ) h.node hread with ⟨_, hw⟩ | ⟨_, _, _, hr₀⟩
      · rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
        · rw [hv] at hw
          cases hw
        · rw [hv] at hw
          cases hw
      rw [mg_snoc _ hne]
      exact .cyclicResBorrow ih hr₀ hl₀ rfl

/-- Storage separation after the merge. -/
theorem separated :
    Separated (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) w) (mrlσ σ φs φ) where
  locUnique ρ' q q' hl hl' := by
    obtain ⟨q₀, h₀, rfl⟩ := h.loc_bwd hl
    obtain ⟨q₀', h₀', rfl⟩ := h.loc_bwd hl'
    rw [h.sep.locUnique _ _ _ h₀ h₀']
  inPlace ρa ρb q Pi va vb hla hlb hra hrb hca hcb := by
    obtain ⟨q₀, h₀, hq₀⟩ := h.loc_bwd hla
    obtain ⟨q₁, h₁, hq₁⟩ := h.loc_bwd hlb
    have hb_cases := mg_read (τ := τ) h.node hrb
    rcases mg_read (τ := τ) h.node hra with ⟨hρa, _⟩ | ⟨_, hpa, hfa, hra₀⟩
    · subst hρa
      cases h.root_loc h₀
      rw [mrl_not h.hφ] at hq₀
      subst hq₀
      rcases mrl_cases (φs := φs) (φ := φ) q₁ with ⟨k, hk, hq₁e, hq₁m⟩ | ⟨_, hq₁m⟩
      · rw [hq₁m] at hq₁
        have hPi : Pi = .field k :: q₁.projs := congrArg Path.projs hq₁
        subst hPi
        rcases hb_cases with ⟨hρb, _⟩ | ⟨_, _, hfb, hrb₀⟩
        · subst hρb
          have hb0 := h.root_loc h₁
          have hφk : φs[k] = φ := by
            rw [hb0] at hq₁e
            exact (congrArg Path.id_block hq₁e).symm
          exact absurd (hφk ▸ List.getElem_mem hk) h.hφ
        · have hk' : k < vs.length := h.hlen ▸ hk
          obtain ⟨c, xc, hin, hrc, hcc, hlc⟩ := Loc.concreteRoot h.env h.sep h.σl _
            (h.pend_loc hk) (u := vs.reverse[vs.length - 1 - k]'(by simp; omega)) (by
              have he' : vs.length - k = (vs.length - 1 - k) + 1 := by omega
              rw [he']
              refine EnvRead.cons_succ.mpr (.base ?_ (.base rfl rfl))
              simp only [LLBC.Env.lookup]
              rw [consNamedList_get (by simp; omega)]
              rfl)
          rw [hq₁e] at h₁
          have hold := h.sep.inPlace _ _ ⟨φs[k], []⟩ q₁.projs _ _ hlc h₁ hrc hrb₀ hcc hcb
          have hp := h.inPlace_fwd (hin.trans hold) (by simp; omega)
          rw [mf_pend hk', hfb] at hp
          exact .field (root_read Ω tmp w) (h.node_hasField hk') hp rfl
      · rw [hq₁m] at hq₁
        rcases hb_cases with ⟨hρb, _⟩ | ⟨_, hpb, _, _⟩
        · subst hρb
          have hb0 := h.root_loc h₁
          rw [hb0] at hq₁
          have := projs_append_nil (π := ⟨φ, []⟩) hq₁
          subst this
          exact .base rfl rfl
        · exact absurd (congrArg Path.id_block hq₁).symm (h.loc_ne_zero h₁ hpb)
    · rcases hb_cases with ⟨hρb, _⟩ | ⟨_, hpb, hfb, hrb₀⟩
      · subst hρb
        rw [h.root_loc h₁, mrl_not h.hφ] at hq₁
        rcases mrl_cases (φs := φs) (φ := φ) q₀ with ⟨k, hk, hq₀e, hq₀m⟩ | ⟨_, hq₀m⟩
        · rw [hq₀m] at hq₀
          subst hq₀
          have := congrArg Path.projs hq₁
          change (PathElem.field k :: q₀.projs) ++ Pi = [] at this
          simp at this
        · rw [hq₀m] at hq₀
          subst hq₀
          exact absurd (show q.id_block = φ from congrArg Path.id_block hq₁)
            (h.loc_ne_zero h₀ hpa)
      · have hold : InPlace ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ))
            (mg vs.length ρa) Pi (mg vs.length ρb) := by
          rcases mrl_cases (φs := φs) (φ := φ) q₀ with ⟨k, hk, hq₀e, hq₀m⟩ |
            ⟨hq₀n, hq₀m⟩
          · rw [hq₀m] at hq₀
            subst hq₀
            rcases mrl_cases (φs := φs) (φ := φ) q₁ with ⟨k', hk', hq₁e, hq₁m⟩ |
              ⟨hq₁n, hq₁m⟩
            · rw [hq₁m] at hq₁
              have hpr := congrArg Path.projs hq₁
              change (PathElem.field k :: q₀.projs) ++ Pi = .field k' :: q₁.projs at hpr
              simp only [List.cons_append, List.cons.injEq, PathElem.field.injEq] at hpr
              obtain ⟨rfl, hY⟩ := hpr
              have he : q₁ = q₀ ++ Pi := by
                rw [hq₁e, hq₀e]
                change (⟨φs[k], q₁.projs⟩ : Path) = ⟨φs[k], q₀.projs ++ Pi⟩
                rw [hY]
              rw [he] at h₁
              exact h.sep.inPlace _ _ _ Pi _ _ h₀ h₁ hra₀ hrb₀ hca hcb
            · rw [hq₁m] at hq₁
              exact absurd (congrArg Path.id_block hq₁).symm (h.loc_ne_zero h₁ hpb)
          · rw [hq₀m] at hq₀
            subst hq₀
            rcases mrl_cases (φs := φs) (φ := φ) q₁ with ⟨k', hk', hq₁e, hq₁m⟩ |
              ⟨hq₁n, hq₁m⟩
            · rw [hq₁m] at hq₁
              exact absurd (show q.id_block = φ from congrArg Path.id_block hq₁)
                (h.loc_ne_zero h₀ hpa)
            · rw [hq₁m] at hq₁
              rw [← hq₁] at h₁
              exact h.sep.inPlace _ _ _ Pi _ _ h₀ h₁ hra₀ hrb₀ hca hcb
        have := h.inPlace_fwd hold hpa
        rwa [hfa, hfb] at this
  boxFresh b i x hb hm := by
    refine h.sep.boxFresh b i x hb ?_
    rcases List.mem_cons.mp hm with he | hm
    · rw [he]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hm)
  blocksDistinct := by
    have hnd := h.sep.blocksDistinct
    rw [List.filterMap_cons, List.filterMap_append] at hnd
    rw [List.filterMap_cons]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, (List.nodup_cons.mp hnd).2.of_append_right⟩
    exact (List.nodup_cons.mp hnd).1 (List.mem_append_right _ hm)

end MgSetup

end MergeRel

theorem Aligned.unpend {tmp : String} {Ω_l : Env} {es : List LLBC.EnvElem} :
    ∀ {P : List BlockId} {L : List LLBC.Value}, P.length = L.length →
      Aligned (P.map (EnvElem.binding tmp) ++ Ω_l)
        (L.map (LLBC.EnvElem.binding (.named tmp)) ++ es) → Aligned Ω_l es
  | [], [], _, h => h
  | _ :: P, _ :: L, hlen, h => Aligned.unpend (P := P) (L := L) (Nat.succ.inj hlen) h.uncons
  | [], _ :: _, hlen, _ => by cases hlen
  | _ :: _, [], hlen, _ => by cases hlen

theorem Values.ids_subset {vs : List Value} {s : Finset BlockId} (h : ∀ v ∈ vs, v.ids ⊆ s) :
    Values.ids vs ⊆ s := by
  induction vs with
  | nil => simp [Values.ids]
  | cons v vs ih =>
      simp only [Values.ids, Finset.union_subset_iff]
      exact ⟨h v (List.mem_cons_self ..), ih fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem mapM_layoutCompat :
    ∀ {vs_l : List Value} {vs : List LLBC.Value} (hlen : vs_l.length = vs.length),
      (∀ k (hk : k < vs_l.length), LayoutCompat D vs_l[k] (vs[k]'(hlen ▸ hk))) →
      ∃ τs_l τs, vs_l.mapM (Value.layout D) = some τs_l ∧
        vs.mapM (LLBC.Value.layout D) = some τs ∧
        ∃ hτ : τs_l.length = τs.length, ∀ i (hi : i < τs_l.length),
          BC.Compat D τs_l[i] (τs[i]'(hτ ▸ hi))
  | [], [], _, _ => ⟨[], [], rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | [], _ :: _, hlen, _ => by cases hlen
  | _ :: _, [], hlen, _ => by cases hlen
  | v_l :: vs_l, v :: vs, hlen, h => by
      obtain ⟨τ_l, τ, hl, hr, hc⟩ := h 0 (Nat.succ_pos _)
      obtain ⟨τs_l, τs, h₁, h₂, hτ, hall⟩ := mapM_layoutCompat (Nat.succ.inj hlen)
        (fun k hk => h (k + 1) (Nat.succ_lt_succ hk))
      simp only [List.getElem_cons_zero] at hl hr
      refine ⟨τ_l :: τs_l, τ :: τs, by simp [List.mapM_cons, hl, h₁],
        by simp [List.mapM_cons, hr, h₂], by simp [hτ], fun i hi => ?_⟩
      cases i with
      | zero => exact hc
      | succ i => exact hall i (by simpa using hi)

section MergeLocal

variable {Ω : LLBC.Env} {tmp : String} {vs : List LLBC.Value} {τ : BC.Value} {w : LLBC.Value}
  {Ω_l : Env} {σ : IdSubst} {φ : BlockId} {φs : List BlockId} {H₁ H₂ : Heap} {w_l : Value}
  {vs_l : List Value}

namespace MgSetup

variable (h : MgSetup D Ω tmp vs τ w Ω_l σ φ φs)
include h

/-- The local conditions of the merged state at every reached location. -/
theorem localOK
    (hrel0 : ∀ n, EnvRel D H₁ ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ)) σ n
      (.binding tmp φ :: (pendEnv tmp φs ++ Ω_l))
      ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ)))
    (hwl : (w = .tuple vs ∧ w_l = .tuple vs_l) ∨
      (∃ T c τs, w = .adt T c τs vs ∧ w_l = .adt T c τs vs_l))
    (hvl : vs_l.length = vs.length) (hlcw : LayoutCompat D w_l w)
    (hH₂φ : H₂.lookup φ = some (.value w_l))
    (hHk : ∀ k (hk : k < φs.length), H₁.lookup φs[k] =
      some (.value (vs_l[k]'(by rw [hvl, ← h.hlen]; exact hk))))
    (hHo : ∀ b, b ∉ φs → b ≠ φ → H₁.lookup b = H₂.lookup b)
    (hnp : ∀ q π' τ', HeapRead H₁ q (.ptr π' τ') → π'.id_block ∉ φs ∧ π'.id_block ≠ φ)
    (ρ' : LLBC.Path) (q : Path) (hr : Reach (Ω.cons (.named tmp) w) ρ')
    (hl : Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) w) (mrlσ σ φs φ) ρ' q) :
    ∃ v_r x, LLBC.EnvRead (Ω.cons (.named tmp) w) ρ' v_r ∧ HeapRead H₂ q x ∧
      LocalOK D H₂ (Ω.cons (.named tmp) w) (mrlσ σ φs φ) q x v_r := by
  obtain ⟨q₀, hl₀, rfl⟩ := h.loc_bwd hl
  obtain ⟨u₀, x_l, hu₀, hx, hok, _⟩ := Reach.localOK h.env h.sep hrel0 (h.reach_bwd hr) hl₀
  obtain ⟨u, hu⟩ := hr.read
  rcases mg_read (τ := τ) h.node hu with ⟨hρ, _⟩ | ⟨_, hpos, _, hu₀'⟩
  · subst hρ
    cases h.root_loc hl₀
    rw [mrl_not h.hφ]
    refine ⟨w, w_l, root_read Ω tmp w, .base rfl hH₂φ (.empty rfl rfl), hlcw, ?_⟩
    rcases hwl with ⟨hw, hwl'⟩ | ⟨T, c, τs, hw, hwl'⟩
    · rw [hw, hwl']
      exact ⟨vs_l, rfl, hvl⟩
    · rw [hw, hwl']
      exact ⟨vs_l, rfl, hvl⟩
  · cases LLBC.EnvRead.deterministic hu₀' hu₀
    have hx' : HeapRead H₂ (mrl φs φ q₀) x_l := by
      rcases mrl_cases (φs := φs) (φ := φ) q₀ with ⟨k, hk, hq₀e, hq₀m⟩ | ⟨hn, hq₀m⟩
      · rw [hq₀m]
        have hk' : k < vs_l.length := by rw [hvl, ← h.hlen]; exact hk
        have hroot : HeapRead H₁ (⟨φs[k], []⟩ : Path) (vs_l[k]'hk') :=
          .base rfl (hHk k hk) (.empty rfl rfl)
        have hY : Read (vs_l[k]'hk') q₀.projs x_l := by
          refine HeapRead.below hroot ?_
          rw [hq₀e] at hx
          exact hx
        have hw₂ : HeapRead H₂ (⟨φ, []⟩ : Path) w_l := .base rfl hH₂φ (.empty rfl rfl)
        rcases hwl with ⟨_, hwl'⟩ | ⟨T, c, τs, _, hwl'⟩
        · subst hwl'
          exact HeapRead.append (hw₂.fieldTuple hk') hY
        · subst hwl'
          exact HeapRead.append (hw₂.fieldAdt hk') hY
      · rw [hq₀m]
        exact hx.transfer (hHo _ hn (h.loc_ne_zero hl₀ hpos))
    have hpos' : ∀ {ρ_b : LLBC.Path} {x : LLBC.Value},
        LLBC.EnvRead ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ)) ρ_b x →
        (∀ τ', x ≠ .bot τ') → ρ_b.pos ≠ 0 := by
      intro ρ_b x hb hne h0
      obtain ⟨j, X⟩ := ρ_b
      change j = 0 at h0
      subst h0
      exact hne _ (read_bot_inv (EnvRead.cons_zero.mp hb)).2
    have htr : ∀ {π' : Path} {τ' : BC.Value} {v' : Value}, x_l = .ptr π' τ' →
        HeapRead H₁ π' v' → HeapRead H₂ π' v' := by
      intro π' τ' v' hxp hh
      obtain ⟨h1, h2⟩ := hnp _ _ _ (hxp ▸ hx)
      exact hh.transfer (hHo _ h1 h2)
    refine ⟨u₀, x_l, hu, hx', hok.transportPL (R := fun a c => a = c) (.refl rfl)
      (LayRel.refl _) (PLayRel.refl _) (fun _ _ _ _ => rfl) (fun vs' _ he => ⟨vs', he, rfl⟩)
      (fun _ _ _ vs' _ he => ⟨vs', he, rfl⟩) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun ℓ _ hp => by simp [mrlσ, hp])
      (fun ℓ π' τ' _ hp hxp => by
        have := (hnp _ _ _ (hxp ▸ hx)).1
        simp [mrlσ, hp, mrl_not this])
      (fun _ _ hb => hb) ?_ ?_ ?_ ?_ ?_
      (fun _ _ _ _ v' _ _ hxp hh => ⟨v', htr hxp hh⟩)
      (fun _ _ _ _ v' _ _ _ _ hxp _ hh => ⟨v', htr hxp hh, PLayRel.refl _⟩)
      (fun _ _ _ _ v' _ _ hxp hh => ⟨v', htr hxp hh, PLayRel.refl _⟩)
      (fun _ _ _ _ v' _ _ hxp hh => ⟨v', htr hxp hh, PLayRel.refl _⟩)
      (fun _ _ _ _ v' _ _ hxp hh => ⟨v', htr hxp hh⟩)⟩
    · intro ℓ τ' ρ_b w' _ hb
      exact ⟨_, _, mf_read h.node hb (hpos' hb (fun _ he => by cases he))⟩
    · intro ℓ τ' ρ_b τ_b w' _ hb
      exact ⟨_, _, _, mf_read h.node hb (hpos' hb (fun _ he => by cases he))⟩
    · intro ℓ τ' ρ_l w' τ_f _ hl'
      exact ⟨_, _, _, mf_read h.node hl' (hpos' hl' (fun _ he => by cases he))⟩
    · intro ℓ τ' ρ_l τ_f w' _ hl'
      exact ⟨_, _, _, mf_read h.node hl' (hpos' hl' (fun _ he => by cases he))⟩
    · intro ℓ τ' ρ_l w' _ hsl
      rcases mg_read (τ := τ) h.node hsl with ⟨_, hw⟩ | ⟨_, _, _, hsl₀⟩
      · rcases h.node.shape with hv | ⟨T, c, τs, hv⟩
        · rw [hv] at hw
          cases hw
        · rw [hv] at hw
          cases hw
      · exact ⟨_, _, hsl₀⟩

end MgSetup

end MergeLocal

/-- The pending roots of a merge: each LLBC root is layout-compatible with its PL
    block and layout-well-formed. -/
theorem VInv.pendRoots {S : State} {tmp : String} {Hv : Heap} {Ω_p : Env} {Ω : LLBC.Env}
    {vs : List LLBC.Value} {vs_l : List Value} {φs : List BlockId}
    (h : VInv D S tmp (updAll Hv φs vs_l) (pendEnv tmp φs ++ Ω_p) (consNamedList tmp vs.reverse Ω))
    (hlen : vs_l.length = vs.length) (hφlen : φs.length = vs.length) (hnd : φs.Nodup) :
    ∀ k (hk : k < vs.length),
      LayoutCompat D (vs_l[k]'(by omega)) vs[k] ∧ LayoutWf D vs[k] := by
  have hφlen' : φs.length = vs_l.length := hφlen.trans hlen.symm
  obtain ⟨σ, hn⟩ := h.nInv
  rw [List.append_assoc] at hn
  intro k hk
  have hkφ : k < φs.length := by omega
  have hm := MatchedBinder.pending (tmp := tmp) (Ω_l := Ω_p ++ S.env) (Ω := Ω)
    (P := φs.reverse) (L := vs.reverse) (by simp [hφlen]) (j := φs.length - 1 - k)
    (by simp; omega)
  rw [List.getElem_reverse] at hm
  simp only [show φs.length - 1 - (φs.length - 1 - k) = k by omega] at hm
  have hl : Loc (pendEnv tmp φs ++ (Ω_p ++ S.env)) (consNamedList tmp vs.reverse Ω) σ
      ⟨φs.length - 1 - k, []⟩ ⟨φs[k], []⟩ := by
    refine .binder (x := tmp) ?_ rfl rfl
    rw [pendEnv_eq, consNamedList_elems]
    exact hm
  have hj : φs.length - 1 - k < vs.reverse.length := by simp; omega
  have hget := consNamedList_get (tmp := tmp) (Ω := Ω) hj
  have hvk : vs.reverse[φs.length - 1 - k] = vs[k] := by
    rw [List.getElem_reverse]
    congr 1
    omega
  have hr : LLBC.EnvRead (consNamedList tmp vs.reverse Ω) ⟨φs.length - 1 - k, []⟩ vs[k] := by
    refine .base ?_ (.base rfl rfl)
    simp only [LLBC.Env.lookup]
    rw [hget, ← hvk]
    rfl
  obtain ⟨v_r, x, hr', hh, hok, _⟩ := Reach.localOK hn.env hn.sep hn.rel (.root hget rfl) hl
  cases LLBC.EnvRead.deterministic hr' hr
  have hh' : HeapRead (updAll Hv φs vs_l) (⟨φs[k], []⟩ : Path) (vs_l[k]'(by omega)) :=
    .base rfl (updAll_lookup hnd hφlen' hkφ) (.empty rfl rfl)
  cases HeapRead.deterministic hh hh'
  exact ⟨hok.1, hn.env.layoutWf_read hr⟩

theorem VInv.merge {S : State} {tmp : String} {Hv : Heap} {Ω_p : Env} {Ω : LLBC.Env}
    {vs : List LLBC.Value} {vs_l : List Value} {φs : List BlockId}
    (h : VInv D S tmp (updAll Hv φs vs_l) (pendEnv tmp φs ++ Ω_p) (consNamedList tmp vs.reverse Ω))
    (hlen : vs_l.length = vs.length) (hφlen : φs.length = vs.length)
    (hfresh : ∀ φ ∈ φs, φ ∉ Hv.dom) (hnd : φs.Nodup)
    {w : LLBC.Value} {w_l : Value}
    (hnode : (w = .tuple vs ∧ w_l = .tuple vs_l) ∨
      (∃ T c τs, w = .adt T c τs vs ∧ w_l = .adt T c τs vs_l))
    (hloc : localLayout D w) :
    ∃ φ, φ ∉ Hv.dom ∧
      VInv D S tmp (Hv.update φ (.value w_l)) (.binding tmp φ :: Ω_p) (Ω.cons (.named tmp) w) := by
  have hφlen' : φs.length = vs_l.length := hφlen.trans hlen.symm
  have N := Node.of hnode
  obtain ⟨σ, hn⟩ := h.nInv
  rw [List.append_assoc] at hn
  have hroot := h.pendRoots hlen hφlen hnd
  have hlcw : LayoutCompat D w_l w ∧ ∃ τ_w, w.layout D = some τ_w := by
    rcases hnode with ⟨hw, hwl⟩ | ⟨T, c, τs, hw, hwl⟩
    · subst hw hwl
      obtain ⟨τs_l, τs, h₁, h₂, hτ, hall⟩ := mapM_layoutCompat (D := D) hlen
        (fun k hk => (hroot k (by omega)).1)
      exact ⟨⟨.tuple τs_l, .tuple τs, by simp [Value.layout, h₁],
        by simp [LLBC.Value.layout, h₂], .tuple rfl rfl hτ hall⟩, .tuple τs,
        by simp [LLBC.Value.layout, h₂]⟩
    · subst hw hwl
      obtain ⟨T_d, hT, _⟩ := hloc
      refine ⟨⟨.adt T (List.replicate T_d.lifetimes.length none) τs,
        .adt T (List.replicate T_d.lifetimes.length LLBC.erasedLifetime) τs,
        by simp [Value.layout, hT], by simp [LLBC.Value.layout, hT], .reflOld ?_⟩,
        .adt T (List.replicate T_d.lifetimes.length LLBC.erasedLifetime) τs,
        by simp [LLBC.Value.layout, hT]⟩
      simp [LLBC.erasedLifetime]
  obtain ⟨τ_w, hτw⟩ := hlcw.2
  have hwf : LayoutWf D w := by
    refine .intro ⟨τ_w, hτw⟩ (fun u hu => ?_) hloc
    rw [N.ch] at hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    exact (hroot k hk).2
  obtain ⟨τ_l, τ_r, hl1, hr1, hc1⟩ := hlcw.1
  rw [hτw] at hr1
  cases hr1
  have hbl : (LLBC.Value.bot τ_w).layout D = some τ_w := by simp [LLBC.Value.layout]
  have hwf0 : LayoutWf D (.bot τ_w) := .intro ⟨τ_w, hbl⟩ (fun _ hm => by cases hm) trivial
  obtain ⟨φ, hφ⟩ := fresh_block (updAll Hv φs vs_l).dom
  have hφHv : φ ∉ Hv.dom := fun hm => hφ ((mem_dom_updAll hφlen').mpr (.inl hm))
  have hφφs : φ ∉ φs := fun hm => hφ ((mem_dom_updAll hφlen').mpr (.inr hm))
  obtain ⟨henv0, hsep0, hrel0⟩ := NInv.push (tmp := tmp) hn hφ (.bot rfl) hwf0
    (.bottom rfl rfl ⟨τ_l, hl1, hc1⟩ ⟨τ_l, τ_w, hl1, hbl, hc1⟩)
    (fun _ _ _ hX => by cases (read_bot_inv hX).2) (fun _ _ _ hX => by cases (read_bot_inv hX).2)
  have hσl0 : ∀ m q X ℓ, Loc (.binding tmp φ :: (pendEnv tmp φs ++ (Ω_p ++ S.env)))
      ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ_w)) σ m q →
      LLBC.EnvRead ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ_w)) m X →
      loan X = some ℓ → ∃ p, σ.loan ℓ = some p := by
    intro m q X ℓ hl hX hℓ
    rcases Loc.push_cases (.bot rfl) hl with ⟨Xl, rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
    · rw [(read_bot_inv (EnvRead.cons_zero.mp hX)).2] at hℓ
      cases hℓ
    · exact hn.σl _ _ _ _ h₀ hX.unshift hℓ
  have hblk0 : ∀ m q, Loc (.binding tmp φ :: (pendEnv tmp φs ++ (Ω_p ++ S.env)))
      ((consNamedList tmp vs.reverse Ω).cons (.named tmp) (.bot τ_w)) σ m q →
      q.id_block = φ → m = ⟨0, []⟩ := by
    intro m q hl hq
    rcases Loc.push_cases (.bot rfl) hl with ⟨Xl, rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
    · rw [loc_zero_bot hl]
    · exact absurd (hq ▸ hn.dom _ _ h₀) hφ
  have hM : MgSetup D Ω tmp vs τ_w w (Ω_p ++ S.env) σ φ φs :=
    ⟨N, henv0, hsep0, hσl0, hblk0, hφlen, hnd, hφφs⟩
  have henv' := mergeEnvInv N henv0 hwf
  have hpendS : ∀ i, i ∈ φs → i ∉ S.heap.dom := by
    intro i hi
    refine (h.pend tmp i (List.mem_append_left _ ?_)).2.1
    rw [pendEnv_eq]
    simpa using hi
  have hids : w_l.ids ⊆ S.heap.dom := by
    have hall : ∀ v ∈ vs_l, v.ids ⊆ S.heap.dom := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      exact h.vals _ _ (updAll_lookup hnd hφlen' (k := k) (by omega))
    rcases hnode with ⟨_, hwl⟩ | ⟨T, c, τs, _, hwl⟩
    · subst hwl
      exact Values.ids_subset hall
    · subst hwl
      exact Values.ids_subset hall
  have hφS : φ ∉ S.heap.dom := fun hm => hφ (h.mem_dom hm)
  have hvals₁ : ∀ i v, ((updAll Hv φs vs_l).update φ (.value w_l)).lookup i = some (.value v) →
      v.ids ⊆ S.heap.dom := by
    intro i v hv
    by_cases hi : i = φ
    · subst hi
      rw [Heap.lookup_update_self] at hv
      cases hv
      exact hids
    · rw [Heap.lookup_update_ne _ _ hi] at hv
      exact h.vals i v hv
  have hnp : ∀ q π' τ', HeapRead ((updAll Hv φs vs_l).update φ (.value w_l)) q (.ptr π' τ') →
      π'.id_block ∉ φs ∧ π'.id_block ≠ φ := by
    intro q π' τ' hq
    cases hq with
    | base _ hlk hrd =>
        have hm : π'.id_block ∈ (Value.ptr π' τ').ids := by simp [Value.ids]
        have hS := hvals₁ _ _ hlk (Read.ids_subset hrd hm)
        exact ⟨fun hm' => hpendS _ hm' hS, fun he => hφS (he ▸ hS)⟩
  have hHo : ∀ b, b ∉ φs → b ≠ φ → ((updAll Hv φs vs_l).update φ (.value w_l)).lookup b =
      (Hv.update φ (.value w_l)).lookup b := by
    intro b hb hbφ
    rw [Heap.lookup_update_ne _ _ hbφ, Heap.lookup_update_ne _ _ hbφ, updAll_lookup_not hb]
  have hHk : ∀ k (hk : k < φs.length), ((updAll Hv φs vs_l).update φ (.value w_l)).lookup φs[k] =
      some (.value (vs_l[k]'(by omega))) := by
    intro k hk
    have hne : φs[k] ≠ φ := fun he => hφφs (he ▸ List.getElem_mem hk)
    rw [Heap.lookup_update_ne _ _ hne]
    exact updAll_lookup hnd hφlen' hk
  have hal : Aligned (Ω_p ++ S.env) Ω.elems := by
    have := ((hrel0 1).aligned).uncons
    change Aligned (pendEnv tmp φs ++ (Ω_p ++ S.env)) (consNamedList tmp vs.reverse Ω).elems
      at this
    rw [pendEnv_eq, consNamedList_elems] at this
    exact Aligned.unpend (by simp [hφlen]) this
  have hrel' := EnvRel.ofLocal henv' (.binder hal rfl rfl)
    (hM.localOK hrel0 hnode hlen ⟨τ_l, τ_w, hl1, hτw, hc1⟩ (Heap.lookup_update_self _ _ _)
      hHk hHo hnp)
  have hpΩp : ∀ x i, EnvElem.binding x i ∈ Ω_p → i ∉ φs :=
    fun x i hm => hM.pend_not_mem (List.mem_append_left _ hm)
  refine ⟨φ, hφHv, ⟨h.closed, fun i hi => ?_, fun x i hm => ?_, fun hm => ?_, fun i hi => ?_,
    fun i w' hw' => ?_, henv', _, hM.separated, hrel'⟩⟩
  · have hiφ : i ≠ φ := fun he => hφS (he ▸ hi)
    rw [Heap.lookup_update_ne _ _ hiφ, ← updAll_lookup_not (fun hm => hpendS i hm hi)]
    exact h.ext i hi
  · rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact ⟨rfl, hφS, Heap.mem_dom_update.mpr (.inl rfl)⟩
    · obtain ⟨hx, hi, hd⟩ := h.pend x i (List.mem_append_right _ hm)
      refine ⟨hx, hi, Heap.mem_dom_update.mpr (.inr ?_)⟩
      rcases (mem_dom_updAll hφlen').mp hd with hd | hd
      · exact hd
      · exact absurd hd (hpΩp x i hm)
  · rcases List.mem_cons.mp hm with he | hm
    · cases he
    · exact h.noFrame (List.mem_append_right _ hm)
  · rcases Heap.mem_dom_update.mp hi with rfl | hi
    · exact .inr ⟨tmp, List.mem_cons_self ..⟩
    · rcases h.dom i ((mem_dom_updAll hφlen').mpr (.inl hi)) with hs | ⟨x, hx⟩
      · exact .inl hs
      · rcases List.mem_append.mp hx with hx | hx
        · rw [pendEnv_eq] at hx
          have : i ∈ φs := (by simpa using hx : i ∈ φs ∧ tmp = x).1
          exact absurd hi (hfresh i this)
        · exact .inr ⟨x, List.mem_cons_of_mem _ hx⟩
  · by_cases hi : i = φ
    · subst hi
      rw [Heap.lookup_update_self] at hw'
      cases hw'
      exact hids
    · rw [Heap.lookup_update_ne _ _ hi] at hw'
      by_cases hiφ : i ∈ φs
      · rw [Heap.lookup_eq_none_of_notMem_dom (hfresh i hiφ)] at hw'
        cases hw'
      · rw [← updAll_lookup_not hiφ] at hw'
        exact h.vals i w' hw'

end BorrowCheck.PL.Sim

end
