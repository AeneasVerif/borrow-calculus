/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenListsWf — the first two points of
  `hidden_wf(Γ, Ω)` along writes

  `Env.HiddenListsWf Γ Ω` is `hidden_wf(Γ, Ω)` (`Env.HiddenWf`) without its third point
  (the BC views of the named bindings): the hidden lifetimes are live, not frozen and
  unconstrained, and the hidden lists of `Ω` (`Env.ListsIn Γ.hidden Ω`) hold distinct
  hidden lifetimes. It is the conjunct carried by the lifetime-ending phase
  (`Env.ReorgInvariant.hiddenListsWf`).

  The lists of an environment survive a write of a value `new` whose lists are
  well formed and fresh outside the written place (`Env.ListsIn.write`), in particular a
  write keeping or dropping the lists of the overwritten value (`Env.ListsIn.write_kept`)
  and a give-back moving the content of a borrow to its loan (`Env.ListsIn.giveBack`).
-/
module

public import BorrowCheck.LLBCA.Hidden
public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeListsWf
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.NoSelfList

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The second point of `hidden_wf`, for a set `H` of hidden lifetimes: the hidden lists
    of the ADT values read in `Ω` hold lifetimes of `H`, are duplicate-free and pairwise
    disjoint at distinct paths. Proof-only. -/
def Env.ListsIn (H : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (π : Path) (T : String) (n : Nat) (cons : Bool)
      (αs? : Option (List (Option Lifetime))) (τs : List BC.Value) (υs : List Value)
      (ηs : List Lifetime) (τ_h_0? : Option BC.Value),
    EnvRead Ω π (.adt T n cons αs? τs υs ηs τ_h_0?) →
    ηs.toFinset ⊆ H ∧ ηs.Nodup ∧
    ∀ (π' : Path) (T' : String) (n' : Nat) (cons' : Bool)
      (αs'? : Option (List (Option Lifetime))) (τs' : List BC.Value) (υs' : List Value)
      (ηs' : List Lifetime) (τ'_h_0? : Option BC.Value),
      EnvRead Ω π' (.adt T' n' cons' αs'? τs' υs' ηs' τ'_h_0?) → π' ≠ π →
      ηs.toFinset ∩ ηs'.toFinset = ∅

/-- The first two points of `hidden_wf(Γ, Ω)`. Proof-only. -/
def Env.HiddenListsWf (Γ : LftCtx) (Ω : Env) : Prop :=
  (Γ.hidden ⊆ Γ.live ∧
    Γ.hidden ∩ Γ.frozen = ∅ ∧
    ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.constraints → α ∉ Γ.hidden ∧ β ∉ Γ.hidden) ∧
  Env.ListsIn Γ.hidden Ω

theorem Env.HiddenWf.listsWf {Γ : LftCtx} {Ω : Env} (h : Env.HiddenWf Γ Ω) :
    Env.HiddenListsWf Γ Ω :=
  ⟨h.1, h.2.1⟩

theorem Env.HiddenListsWf.hiddenWf {Γ : LftCtx} {Ω : Env} (h : Env.HiddenListsWf Γ Ω)
    (hnamed : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings →
      v.toBC.lifetimes ∩ Γ.hidden = ∅) :
    Env.HiddenWf Γ Ω :=
  ⟨h.1, h.2, hnamed⟩

private theorem isPrefix_append (π : Path) (S : PathElems) : π.IsPrefix (π ++ S) :=
  ⟨rfl, List.prefix_append _ _⟩

/-- A strict prefix of `π` is not extended by `π`. -/
private theorem not_isPrefix_of_strict {π q : Path} {S : PathElems} (hπ : π.projs = q.projs ++ S)
    (hS : S ≠ []) : ¬ π.IsPrefix q := by
  rintro ⟨-, hpre⟩
  have hl := hpre.length_le
  rw [hπ, List.length_append] at hl
  have hS' : 0 < S.length := List.length_pos_iff.mpr hS
  omega

/-- The lists of a value read in the environment are well formed and hidden. -/
theorem Env.ListsIn.read {H : Finset Lifetime} {Ω : Env} (h : Env.ListsIn H Ω) {π : Path}
    {v : Value} (hr : EnvRead Ω π v) : v.ListsWf ∧ v.hiddenLists ⊆ H := by
  obtain ⟨pos, P₀⟩ := π
  refine ⟨fun P P' T T' n n' c c' a a' t t' u u' ηs ηs' p p' h₁ h₂ => ?_, fun η hη => ?_⟩
  · obtain ⟨-, hnd, hdis⟩ := h _ _ _ _ _ _ _ _ _ (hr.append h₁)
    refine ⟨hnd, fun hne => ?_⟩
    have := hdis _ _ _ _ _ _ _ _ _ (hr.append h₂) (fun he => hne ?_)
    · exact this
    · simp only [Path.mk.injEq, true_and] at he
      exact (List.append_cancel_left he).symm
  · obtain ⟨S, T, n, c, a, t, u, ηs, p, hS, hm⟩ := Value.mem_hiddenLists.mp hη
    exact (h _ _ _ _ _ _ _ _ _ (hr.append hS)).1 (List.mem_toFinset.mpr hm)

private theorem Env.mem_hiddenLists' {Ω : Env} {η : Lifetime} :
    η ∈ Ω.hiddenLists ↔ ∃ p ∈ Ω.bindings, η ∈ p.2.hiddenLists := by
  unfold Env.hiddenLists
  induction Ω.bindings with
  | nil => simp
  | cons p ps ih => simp [List.foldr_cons, ih]

/-- The hidden lists of the environment are in `H`. -/
theorem Env.ListsIn.envHiddenLists_subset {H : Finset Lifetime} {Ω : Env} (h : Env.ListsIn H Ω) :
    Ω.hiddenLists ⊆ H := by
  intro η hη
  obtain ⟨p, hp, hηp⟩ := Env.mem_hiddenLists'.mp hη
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hp
  refine (h.read (π := ⟨i, []⟩) (.base ?_ (.base rfl rfl))).2 hηp
  simp [Env.lookup, List.getElem?_eq_getElem hi, hget]

/-- (A1) for a value whose hidden lists are hidden. -/
theorem Env.HiddenListsWf.listsFree_of_subset {Γ : LftCtx} {Ω : Env} (h : Env.HiddenListsWf Γ Ω)
    {v : Value} (hs : v.hiddenLists ⊆ Γ.hidden) : v.ListsFree Γ.toLftCtx :=
  Value.ListsFree.of_subset_hidden h.1.2.2 hs

/-- (A1) for a value read in the environment: no constraint of `Γ` has an endpoint in its
    hidden lists (`hidden_wf` 1 and 2). -/
theorem Env.HiddenListsWf.listsFree {Γ : LftCtx} {Ω : Env} (h : Env.HiddenListsWf Γ Ω)
    {π : Path} {v : Value} (hr : EnvRead Ω π v) : v.ListsFree Γ.toLftCtx :=
  Value.ListsFree.of_subset_hidden h.1.2.2 (h.2.read hr).2

/-- (A1) for the value of a binding. -/
theorem Env.HiddenListsWf.listsFree_of_mem {Γ : LftCtx} {Ω : Env} (h : Env.HiddenListsWf Γ Ω)
    {p : Binder × Value} (hp : p ∈ Ω.bindings) : p.2.ListsFree Γ.toLftCtx :=
  h.listsFree_of_subset fun _ hη => h.2.envHiddenLists_subset (Env.mem_hiddenLists'.mpr ⟨p, hp, hη⟩)

open Classical in
/-- List freedom survives `kill(Γ, Α)`, whose constraints are among those of `Γ`. -/
theorem Value.ListsFree.killSet {Γ : LftCtx} {v : Value} (h : v.ListsFree Γ.toLftCtx)
    (Alpha : Finset Lifetime) : v.ListsFree (Γ.killSet Alpha).toLftCtx :=
  h.of_constraints_subset fun _ hc => (Finset.mem_filter.mp hc).1

open Classical in
/-- `hidden_wf` 1 in `kill(Γ, Α)`: its constraints and hidden lifetimes are among those of `Γ`. -/
theorem Env.HiddenListsWf.constraints_killSet {Γ : LftCtx} {Ω : Env} (h : Env.HiddenListsWf Γ Ω)
    (Alpha : Finset Lifetime) :
    ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ (Γ.killSet Alpha).constraints →
      α ∉ (Γ.killSet Alpha).hidden ∧ β ∉ (Γ.killSet Alpha).hidden := by
  intro α β hc
  have h' := h.1.2.2 α β (Finset.mem_filter.mp hc).1
  exact ⟨fun hm => h'.1 (Finset.mem_inter.mp hm).1, fun hm => h'.2 (Finset.mem_inter.mp hm).1⟩

/-- (A1) for a value read in the environment, in `kill(Γ, Α)`. -/
theorem Env.HiddenListsWf.listsFree_killSet {Γ : LftCtx} {Ω : Env} (h : Env.HiddenListsWf Γ Ω)
    (Alpha : Finset Lifetime) {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    v.ListsFree (Γ.killSet Alpha).toLftCtx :=
  (h.listsFree hr).killSet Alpha

/-- (A1) in `kill(Γ, Α)` for a value whose lists are kept from a value read in the
    environment (e.g. along a sealed subtyping sequence, `subtypedValSequence.listsKept`). -/
theorem Env.HiddenListsWf.listsFree_killSet_of_kept {Γ : LftCtx} {Ω : Env}
    (h : Env.HiddenListsWf Γ Ω) (Alpha : Finset Lifetime) {π : Path} {v w : Value}
    (hr : EnvRead Ω π v) (hk : Value.ListsKept v w) : w.ListsFree (Γ.killSet Alpha).toLftCtx :=
  (h.listsFree_of_subset ((hk (h.2.read hr).1).2.trans (h.2.read hr).2)).killSet Alpha

/-- The lists transfer to an environment whose ADT reads are ADT reads of `Ω` at the same
    path with the same hidden list. -/
theorem Env.ListsIn.of_reads {H : Finset Lifetime} {Ω Ω' : Env} (h : Env.ListsIn H Ω)
    (hread : ∀ {π : Path} {T : String} {n : Nat} {c : Bool}
      {a : Option (List (Option Lifetime))} {t : List BC.Value} {u : List Value}
      {ηs : List Lifetime} {p : Option BC.Value},
      EnvRead Ω' π (.adt T n c a t u ηs p) →
      ∃ T₀ n₀ c₀ a₀ t₀ u₀ p₀, EnvRead Ω π (.adt T₀ n₀ c₀ a₀ t₀ u₀ ηs p₀)) :
    Env.ListsIn H Ω' := by
  intro π T n c a t u ηs p hr
  obtain ⟨T₀, n₀, c₀, a₀, t₀, u₀, p₀, hr₀⟩ := hread hr
  obtain ⟨hsub, hnd, hdis⟩ := h _ _ _ _ _ _ _ _ _ hr₀
  refine ⟨hsub, hnd, fun π' T' n' c' a' t' u' ηs' p' hr' hne => ?_⟩
  obtain ⟨T₁, n₁, c₁, a₁, t₁, u₁, p₁, hr₁⟩ := hread hr'
  exact hdis _ _ _ _ _ _ _ _ _ hr₁ hne

private theorem forall₂_getElem?_right {R : Binder × Value → Binder × Value → Prop}
    {l l' : List (Binder × Value)} (hk : List.Forall₂ R l l') :
    ∀ (i : Nat) (x' : Binder × Value), l'[i]? = some x' → ∃ x, l[i]? = some x ∧ R x x' := by
  induction hk with
  | nil => intro i x' h; simp at h
  | cons hab _ ih =>
      intro i x' h
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          exact ⟨_, rfl, hab⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at h ⊢
          exact ih i x' h

/-- The binding at a position of `Ω'` keeps the lists of the binding of `Ω` at the same
    position. -/
private theorem lookup_of_kept {Ω Ω' : Env}
    (hk : List.Forall₂ (fun s t : Binder × Value => Value.ListsKept s.2 t.2)
      Ω.bindings Ω'.bindings) {i : Nat} {v' : Value} (hl : Ω'.lookup i = some v') :
    ∃ v, Ω.lookup i = some v ∧ Value.ListsKept v v' := by
  obtain ⟨⟨b', w'⟩, hget, hw'⟩ := Option.map_eq_some_iff.mp hl
  simp only at hw'
  subst hw'
  obtain ⟨⟨b, w⟩, hget₀, hkw⟩ := forall₂_getElem?_right hk i _ hget
  exact ⟨w, by simp only [Env.lookup, hget₀, Option.map_some], hkw⟩

/-- The lists of the roots at two distinct positions are disjoint. -/
private theorem Env.ListsIn.root_disjoint {H : Finset Lifetime} {Ω : Env}
    (h : Env.ListsIn H Ω) {i j : Nat} {v w : Value} (hv : Ω.lookup i = some v)
    (hw : Ω.lookup j = some w) (hij : j ≠ i) {z : Lifetime} (hz : z ∈ v.hiddenLists)
    (hz' : z ∈ w.hiddenLists) : False := by
  obtain ⟨S, T, n, c, a, t, u, ηs, p, hS, hm⟩ := Value.mem_hiddenLists.mp hz
  obtain ⟨S', T', n', c', a', t', u', ηs', p', hS', hm'⟩ := Value.mem_hiddenLists.mp hz'
  have hdis := (h ⟨i, S⟩ _ _ _ _ _ _ _ _ (.base hv hS)).2.2 ⟨j, S'⟩ _ _ _ _ _ _ _ _
    (.base hw hS') (fun he => hij (congrArg Path.pos he))
  exact Lifetimes.not_mem_of_inter_empty hdis (List.mem_toFinset.mpr hm)
    (List.mem_toFinset.mpr hm')

/-- The lists transfer along a binding-wise transformation keeping or dropping the lists
    of every binding (`Value.ListsKept`). -/
theorem Env.ListsIn.of_kept {H : Finset Lifetime} {Ω Ω' : Env} (h : Env.ListsIn H Ω)
    (hk : List.Forall₂ (fun s t : Binder × Value => Value.ListsKept s.2 t.2)
      Ω.bindings Ω'.bindings) :
    Env.ListsIn H Ω' := by
  intro π T n c a t u ηs p hr
  obtain ⟨pos, P⟩ := π
  cases hr with
  | base hl' hR' =>
      rename_i v'
      obtain ⟨v, hl, hkv⟩ := lookup_of_kept hk hl'
      obtain ⟨hwf, hsubH⟩ := h.read (π := ⟨pos, []⟩) (.base hl (.base rfl rfl))
      obtain ⟨hwf', hsub'⟩ := hkv hwf
      have hmem : ∀ η ∈ ηs, η ∈ v.hiddenLists := fun η hη =>
        hsub' (Value.mem_hiddenLists.mpr ⟨P, T, n, c, a, t, u, ηs, p, hR', hη⟩)
      refine ⟨fun η hη => hsubH (hmem η (List.mem_toFinset.mp hη)),
        (hwf' P P T T n n c c a a t t u u ηs ηs p p hR' hR').1, ?_⟩
      intro π' T' n' c' a' t' u' ηs' p' hr₂ hne
      obtain ⟨pos', P'⟩ := π'
      cases hr₂ with
      | base hl₂' hR₂' =>
          rename_i w'
          by_cases hpos : pos' = pos
          · subst pos'
            have hw : w' = v' := Option.some.inj (hl₂'.symm.trans hl')
            subst w'
            refine (hwf' P P' T T' n n' c c' a a' t t' u u' ηs ηs' p p' hR' hR₂').2 ?_
            intro hP
            exact hne (by rw [hP])
          · obtain ⟨w, hl₂, hkw⟩ := lookup_of_kept hk hl₂'
            obtain ⟨hwfw, -⟩ := h.read (π := ⟨pos', []⟩) (.base hl₂ (.base rfl rfl))
            obtain ⟨-, hsubw⟩ := hkw hwfw
            refine Lifetimes.inter_eq_empty_of fun z hz hz' => ?_
            exact h.root_disjoint hl hl₂ hpos (hmem z (List.mem_toFinset.mp hz))
              (hsubw (Value.mem_hiddenLists.mpr
                ⟨P', T', n', c', a', t', u', ηs', p', hR₂', List.mem_toFinset.mp hz'⟩))

/-- The second point of `hidden_wf` from the roots: every binding's lists are well formed
    and in `H`, and the lists of the bindings at distinct positions are disjoint. -/
theorem Env.ListsIn.of_roots {H : Finset Lifetime} {Ω : Env}
    (hroot : ∀ (i : Nat) (v : Value), Ω.lookup i = some v → v.ListsWf ∧ v.hiddenLists ⊆ H)
    (hdisj : ∀ (i j : Nat) (v w : Value), Ω.lookup i = some v → Ω.lookup j = some w →
      j ≠ i → ∀ z, z ∈ v.hiddenLists → z ∈ w.hiddenLists → False) :
    Env.ListsIn H Ω := by
  intro π T n c a t u ηs p hr
  obtain ⟨pos, P⟩ := π
  cases hr with
  | base hl hR =>
      rename_i v
      obtain ⟨hwf, hsubH⟩ := hroot pos v hl
      have hmem : ∀ η ∈ ηs, η ∈ v.hiddenLists := fun η hη =>
        Value.mem_hiddenLists.mpr ⟨P, T, n, c, a, t, u, ηs, p, hR, hη⟩
      refine ⟨fun η hη => hsubH (hmem η (List.mem_toFinset.mp hη)),
        (hwf P P T T n n c c a a t t u u ηs ηs p p hR hR).1, ?_⟩
      intro π' T' n' c' a' t' u' ηs' p' hr₂ hne
      obtain ⟨pos', P'⟩ := π'
      cases hr₂ with
      | base hl₂ hR₂ =>
          rename_i w
          by_cases hpos : pos' = pos
          · subst pos'
            have hw : w = v := Option.some.inj (hl₂.symm.trans hl)
            subst w
            refine (hwf P P' T T' n n' c c' a a' t t' u u' ηs ηs' p p' hR hR₂).2 ?_
            intro hP
            exact hne (by rw [hP])
          · refine Lifetimes.inter_eq_empty_of fun z hz hz' => ?_
            exact hdisj pos pos' v w hl hl₂ hpos z (hmem z (List.mem_toFinset.mp hz))
              (Value.mem_hiddenLists.mpr
                ⟨P', T', n', c', a', t', u', ηs', p', hR₂, List.mem_toFinset.mp hz'⟩)

/-- **Revealing `Β`.** Along a binding-wise transformation keeping or dropping the lists,
    whose results list no lifetime of `Β`, the lists hold lifetimes of `H ∖ Β`. -/
theorem Env.ListsIn.reveal {H B : Finset Lifetime} {Ω Ω' : Env} (h : Env.ListsIn H Ω)
    (hk : List.Forall₂ (fun s t : Binder × Value => Value.ListsKept s.2 t.2)
      Ω.bindings Ω'.bindings)
    (hB : ∀ (i : Nat) (v' : Value), Ω'.lookup i = some v' → ∀ z ∈ v'.hiddenLists, z ∉ B) :
    Env.ListsIn (H \ B) Ω' := by
  have h' := h.of_kept hk
  intro π T n c a t u ηs p hr
  obtain ⟨hsub, hnd, hdis⟩ := h' π T n c a t u ηs p hr
  refine ⟨fun η hη => Finset.mem_sdiff.mpr ⟨hsub hη, ?_⟩, hnd, hdis⟩
  obtain ⟨pos, P⟩ := π
  cases hr with
  | base hl hR =>
      exact hB pos _ hl η
        (Value.mem_hiddenLists.mpr ⟨P, T, n, c, a, t, u, ηs, p, hR, List.mem_toFinset.mp hη⟩)

/-- **Hiding `Α`.** Along a binding-wise transformation where the binding at position `i`
    has well-formed lists, among those of the source binding and the fresh lifetimes
    `A i ⊆ Α` (disjoint from `H`, and pairwise disjoint between positions), the lists hold
    lifetimes of `H ∪ Α`. -/
theorem Env.ListsIn.hide {H Α : Finset Lifetime} {Ω Ω' : Env} (h : Env.ListsIn H Ω)
    (hΑH : ∀ z ∈ Α, z ∉ H) (A : Nat → Finset Lifetime) (hA : ∀ i, A i ⊆ Α)
    (hAdisj : ∀ i j, j ≠ i → ∀ z, z ∈ A i → z ∈ A j → False)
    (hk : ∀ (i : Nat) (v' : Value), Ω'.lookup i = some v' →
      ∃ v, Ω.lookup i = some v ∧ v'.ListsWf ∧ v'.hiddenLists ⊆ v.hiddenLists ∪ A i) :
    Env.ListsIn (H ∪ Α) Ω' := by
  have hsrc : ∀ (i : Nat) (v : Value), Ω.lookup i = some v → v.hiddenLists ⊆ H :=
    fun i v hl => (h.read (π := ⟨i, []⟩) (.base hl (.base rfl rfl))).2
  refine Env.ListsIn.of_roots (fun i v' hl' => ?_) (fun i j v' w' hl' hl₂' hij z hz hz' => ?_)
  · obtain ⟨v, hl, hwf', hsub⟩ := hk i v' hl'
    refine ⟨hwf', fun z hz => ?_⟩
    rcases Finset.mem_union.mp (hsub hz) with hz | hz
    · exact Finset.mem_union_left _ (hsrc i v hl hz)
    · exact Finset.mem_union_right _ (hA i hz)
  · obtain ⟨v, hl, -, hsub⟩ := hk i v' hl'
    obtain ⟨w, hl₂, -, hsub₂⟩ := hk j w' hl₂'
    rcases Finset.mem_union.mp (hsub hz) with hzv | hzA
    · rcases Finset.mem_union.mp (hsub₂ hz') with hzw | hzA'
      · exact h.root_disjoint hl hl₂ hij hzv hzw
      · exact hΑH z (hA j hzA') (hsrc i v hl hzv)
    · rcases Finset.mem_union.mp (hsub₂ hz') with hzw | hzA'
      · exact hΑH z (hA i hzA) (hsrc j w hl₂ hzw)
      · exact hAdisj i j hij z hzA hzA'

/-- `v'` lists no lifetime of a mutable borrow or reserved loan in its content whenever
    `v` has well-formed and unconstrained lists and does not. Proof-only. -/
def Value.SelfKept (Γ : BC.LftCtx) (v v' : Value) : Prop :=
  v.ListsWf → v.ListsUnconstrained Γ → v.NoSelfList → v'.NoSelfList

theorem Value.SelfKept.refl {Γ : BC.LftCtx} {v : Value} : Value.SelfKept Γ v v :=
  fun _ _ h => h

/-- `Env.NoSelfList` along a binding-wise transformation keeping it on every binding, from
    `hidden_wf`. -/
theorem Env.HiddenWf.noSelfList_of_selfKept {Γ : LftCtx} {Ω Ω' : Env}
    (hhid : Env.HiddenWf Γ Ω) (hns : Ω.NoSelfList)
    (hk : List.Forall₂ (fun s t : Binder × Value => Value.SelfKept Γ.toLftCtx s.2 t.2)
      Ω.bindings Ω'.bindings) :
    Ω'.NoSelfList := by
  refine Env.NoSelfList.of_roots fun i v' hl' => ?_
  obtain ⟨⟨b', w'⟩, hget, hw'⟩ := Option.map_eq_some_iff.mp hl'
  simp only at hw'
  subst hw'
  obtain ⟨⟨b, w⟩, hget₀, hkw⟩ := forall₂_getElem?_right hk i _ hget
  have hl : Ω.lookup i = some w := by simp only [Env.lookup, hget₀, Option.map_some]
  have hr : EnvRead Ω ⟨i, []⟩ w := .base hl (.base rfl rfl)
  exact hkw (Env.ListsIn.read hhid.2.1 hr).1 (hhid.listsUnconstrained hr) (hns.root hl)

/-- `hidden_wf(Γ, Ω')` from `hidden_wf(Γ, Ω)` along a binding-wise transformation in the
    same context that keeps or drops the lists of every binding, when the named BC views
    of `Ω'` avoid the hidden lifetimes. -/
theorem Env.HiddenWf.of_kept {Γ : LftCtx} {Ω Ω' : Env} (hhid : Env.HiddenWf Γ Ω)
    (hkept : List.Forall₂ (fun s t : Binder × Value => Value.ListsKept s.2 t.2)
      Ω.bindings Ω'.bindings)
    (hnamed : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω'.bindings →
      v.toBC.lifetimes ∩ Γ.hidden = ∅) :
    Env.HiddenWf Γ Ω' :=
  ⟨hhid.1, Env.ListsIn.of_kept hhid.2.1 hkept, hnamed⟩

/-- `hidden_wf` after replacing the value of one binding by a value keeping its lists, whose
    BC view avoids the hidden lifetimes when the binding is named. -/
theorem Env.HiddenWf.update {Γ : LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {old new : Value} (hhid : Env.HiddenWf Γ Ω) (hget : Ω.bindings[i]? = some (b, old))
    (hkept : Value.ListsKept old new)
    (hnew : ∀ x, b = .named x → new.toBC.lifetimes ∩ Γ.hidden = ∅) :
    Env.HiddenWf Γ (Ω.update i new) := by
  have hi := (List.getElem?_eq_some_iff.mp hget).1
  have hbi := (List.getElem?_eq_some_iff.mp hget).2
  refine hhid.of_kept ?_ ?_
  · rw [Env.bindings_update Ω i new hget]
    refine List.forall₂_iff_get.mpr ⟨by simp, fun j h₁ h₂ => ?_⟩
    simp only [List.get_eq_getElem]
    by_cases hij : i = j
    · subst hij
      simp only [List.getElem_set_self, hbi]
      exact hkept
    · simp only [List.getElem_set_ne hij]
      exact Value.ListsKept.refl
  · intro x w hm
    rw [Env.bindings_update Ω i new hget] at hm
    rcases List.mem_or_eq_of_mem_set hm with hm | he
    · exact hhid.2.2 x w hm
    · injection he with hb hw
      subst hw
      exact hnew x hb.symm

/-- The named bindings of `Ω` with one binding replaced by a value whose BC view mentions no
    lifetime outside the BC view of the old value avoid the hidden lifetimes in BC. -/
theorem Env.HiddenWf.named_update {Γ : LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {old new : Value} (hhid : Env.HiddenWf Γ Ω) (hget : Ω.bindings[i]? = some (b, old))
    (hsub : new.toBC.lifetimes ⊆ old.toBC.lifetimes) :
    ∀ (x : String) (w : Value), (.named x, w) ∈ (Ω.update i new).bindings →
      w.toBC.lifetimes ∩ Γ.hidden = ∅ := by
  intro x w hm
  rw [Env.bindings_update Ω i new hget] at hm
  rcases List.mem_or_eq_of_mem_set hm with hm | he
  · exact hhid.2.2 x w hm
  · injection he with hb hw
    subst hw hb
    have hold := hhid.2.2 x old (List.mem_of_getElem? hget)
    exact Finset.eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨hzl, hzH⟩ := Finset.mem_inter.mp hz
      exact Finset.notMem_empty z (hold ▸ Finset.mem_inter.mpr ⟨hsub hzl, hzH⟩)

/-- `hidden_wf` after replacing the value of one binding by a value keeping its lists, whose
    BC view mentions no lifetime outside the BC view of the old value. -/
theorem Env.HiddenWf.update_of_subset {Γ : LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {old new : Value} (hhid : Env.HiddenWf Γ Ω) (hget : Ω.bindings[i]? = some (b, old))
    (hkept : Value.ListsKept old new) (hsub : new.toBC.lifetimes ⊆ old.toBC.lifetimes) :
    Env.HiddenWf Γ (Ω.update i new) := by
  refine hhid.update hget hkept fun x hx => ?_
  subst hx
  exact hhid.named_update hget hsub x new (by
    rw [Env.bindings_update Ω i new hget]
    exact List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1))

/-- Writing a value without hidden lists into `v` keeps its lists. -/
theorem Write.listsKept_of_empty {v new v' : Value} {P : PathElems} (hw : Write v P new v')
    (hnew : new.hiddenLists = ∅) : Value.ListsKept v v' := by
  have hcls : ∀ {R : PathElems} {T : String} {n : Nat} {c : Bool}
      {a : Option (List (Option Lifetime))} {t : List BC.Value} {u : List Value}
      {ηs : List Lifetime} {p : Option BC.Value},
      Read v' R (.adt T n c a t u ηs p) →
      ηs = [] ∨ ∃ T₀ n₀ c₀ a₀ t₀ u₀ p₀, Read v R (.adt T₀ n₀ c₀ a₀ t₀ u₀ ηs p₀) := by
    intro R T n c a t u ηs p hr
    rcases hw.read_cases hr with ⟨-, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, -, hSne, old, hold, hwold⟩
    · exact Or.inr ⟨_, _, _, _, _, _, _, hr₀⟩
    · refine Or.inl (List.eq_nil_iff_forall_not_mem.mpr fun η hη => ?_)
      have hm := Value.mem_hiddenLists.mpr ⟨S, T, n, c, a, t, u, ηs, p, hS, hη⟩
      rw [hnew] at hm
      exact Finset.notMem_empty η hm
    · obtain ⟨u₀, rfl⟩ := hwold.adt_out_inv hSne rfl
      exact Or.inr ⟨_, _, _, _, _, _, _, hold⟩
  intro hwf
  refine ⟨fun P P' T T' n n' c c' a a' t t' u u' ηs ηs' p p' hr hr' => ?_, fun η hη => ?_⟩
  · rcases hcls hr with hnil | ⟨T₀, n₀, c₀, a₀, t₀, u₀, p₀, hr₀⟩
    · subst hnil
      exact ⟨List.nodup_nil, fun _ => Finset.empty_inter _⟩
    · rcases hcls hr' with hnil' | ⟨T₁, n₁, c₁, a₁, t₁, u₁, p₁, hr₁⟩
      · subst hnil'
        exact ⟨(hwf P P T₀ T₀ n₀ n₀ c₀ c₀ a₀ a₀ t₀ t₀ u₀ u₀ ηs ηs p₀ p₀ hr₀ hr₀).1,
          fun _ => Finset.inter_empty _⟩
      · exact hwf P P' T₀ T₁ n₀ n₁ c₀ c₁ a₀ a₁ t₀ t₁ u₀ u₁ ηs ηs' p₀ p₁ hr₀ hr₁
  · obtain ⟨R, T, n, c, a, t, u, ηs, p, hr, hm⟩ := Value.mem_hiddenLists.mp hη
    rcases hcls hr with hnil | ⟨T₀, n₀, c₀, a₀, t₀, u₀, p₀, hr₀⟩
    · subst hnil
      cases hm
    · exact Value.mem_hiddenLists.mpr ⟨R, T₀, n₀, c₀, a₀, t₀, u₀, ηs, p₀, hr₀, hm⟩

/-- Writing a value without ADT into `v` keeps its lists. -/
theorem Write.listsKept_noAdt {v new v' : Value} {P : PathElems} (hw : Write v P new v')
    (hnew : ∀ S T n c a t u ηs p, ¬ Read new S (.adt T n c a t u ηs p)) :
    Value.ListsKept v v' :=
  hw.listsKept_of_empty (Value.hiddenLists_eq_empty_of_noAdt hnew)

/-- A value without children which is not an ADT value has no ADT read. -/
theorem Value.noAdt_of_leaf {w : Value} (hleaf : ∀ e, w.childAt e = none)
    (hna : w.ownList = [] ∧ ∀ T n c a t u η p, w ≠ .adt T n c a t u η p) :
    ∀ S T n c a t u η p, ¬ Read w S (.adt T n c a t u η p) := by
  intro S T n c a t u η p hr
  cases S with
  | nil => exact hna.2 _ _ _ _ _ _ _ _ (hr.det (.base rfl rfl)).symm
  | cons e S =>
      obtain ⟨child, hchild, -⟩ := Read.cons_iff.mp hr
      rw [hleaf e] at hchild
      cases hchild

/-- A dead mutable borrow has no ADT read. -/
theorem Value.noAdt_deadMutBorrow (α : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value) :
    ∀ S T n c a t u η p,
      ¬ Read (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c) S (.adt T n c a t u η p) :=
  Value.noAdt_of_leaf (fun e => by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    ⟨rfl, fun _ _ _ _ _ _ _ _ he => by cases he⟩

/-- A mutable loan has no ADT read. -/
theorem Value.noAdt_mutLoan (vis : Bool) (ℓ : LoanId) (α₀ α : Lifetime) (τ_f : BC.Value)
    (τs : List BC.Value) :
    ∀ S T n c a t u η p, ¬ Read (.mutLoan vis ℓ α₀ α τ_f τs) S (.adt T n c a t u η p) :=
  Value.noAdt_of_leaf (fun e => by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    ⟨rfl, fun _ _ _ _ _ _ _ _ he => by cases he⟩

/-- An ADT read after a write is either an ADT read before it, at a path not extending the
    written place, with the same hidden list, or a read in the written value. -/
theorem EnvWrite.adtRead_cases {Ω Ω' : Env} {π q : Path} {new : Value} {T : String}
    {n : Nat} {c : Bool} {a : Option (List (Option Lifetime))} {t : List BC.Value}
    {u : List Value} {ηs : List Lifetime} {p : Option BC.Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω' q (.adt T n c a t u ηs p)) :
    (¬ π.IsPrefix q ∧ ∃ u₀, EnvRead Ω q (.adt T n c a t u₀ ηs p)) ∨
      (∃ S, q = π ++ S ∧ Read new S (.adt T n c a t u ηs p)) := by
  rcases hw.read_cases hr with ⟨hdis, hr₀⟩ | ⟨S, hq, hS⟩ | ⟨S, hπ, hSne, old, hold, hwold⟩
  · exact Or.inl ⟨hdis.1, u, hr₀⟩
  · exact Or.inr ⟨S, hq, hS⟩
  · obtain ⟨u₀, rfl⟩ := hwold.adt_out_inv hSne rfl
    refine Or.inl ⟨not_isPrefix_of_strict (by rw [hπ]; rfl) hSne, u₀, hold⟩

/-- **Writes.** The lists survive the write of a value `new` with well-formed hidden lists,
    whose lifetimes occur in the old environment only at or below the written place. -/
theorem Env.ListsIn.write {H : Finset Lifetime} {Ω Ω' : Env} {π : Path} {new : Value}
    (h : Env.ListsIn H Ω) (hw : EnvWrite Ω π new Ω') (hnew : new.ListsWf)
    (hH : new.hiddenLists ⊆ H)
    (hfresh : ∀ η ∈ new.hiddenLists, ∀ (q : Path) (T : String) (n : Nat) (c : Bool)
      (a : Option (List (Option Lifetime))) (t : List BC.Value) (u : List Value)
      (ηs : List Lifetime) (p : Option BC.Value),
      EnvRead Ω q (.adt T n c a t u ηs p) → η ∈ ηs → π.IsPrefix q) :
    Env.ListsIn H Ω' := by
  intro q T n c a t u ηs p hr
  have hmixed : ∀ {q₁ : Path} {T₁ T₂ : String} {n₁ n₂ : Nat} {c₁ c₂ : Bool}
      {a₁ a₂ : Option (List (Option Lifetime))} {t₁ t₂ : List BC.Value}
      {u₁ u₂ : List Value} {η₁ η₂ : List Lifetime} {p₁ p₂ : Option BC.Value} {S : PathElems},
      ¬ π.IsPrefix q₁ → EnvRead Ω q₁ (.adt T₁ n₁ c₁ a₁ t₁ u₁ η₁ p₁) →
      Read new S (.adt T₂ n₂ c₂ a₂ t₂ u₂ η₂ p₂) →
      η₁.toFinset ∩ η₂.toFinset = ∅ := by
    intro q₁ T₁ T₂ n₁ n₂ c₁ c₂ a₁ a₂ t₁ t₂ u₁ u₂ η₁ η₂ p₁ p₂ S hnp hr₁ hS
    refine Lifetimes.inter_eq_empty_of fun z hz₁ hz₂ => hnp ?_
    exact hfresh z (Value.mem_hiddenLists.mpr ⟨S, _, _, _, _, _, _, _, _, hS,
      List.mem_toFinset.mp hz₂⟩) q₁ _ _ _ _ _ _ _ _ hr₁ (List.mem_toFinset.mp hz₁)
  rcases hw.adtRead_cases hr with ⟨hnp, u₀, hr₀⟩ | ⟨S, rfl, hS⟩
  · obtain ⟨hsub, hnd, hdis⟩ := h _ _ _ _ _ _ _ _ _ hr₀
    refine ⟨hsub, hnd, ?_⟩
    intro q' T' n' c' a' t' u' ηs' p' hr' hne
    rcases hw.adtRead_cases hr' with ⟨-, u₀', hr₀'⟩ | ⟨S', rfl, hS'⟩
    · exact hdis _ _ _ _ _ _ _ _ _ hr₀' hne
    · exact hmixed hnp hr₀ hS'
  · refine ⟨fun η hη => hH (Value.mem_hiddenLists.mpr ⟨S, _, _, _, _, _, _, _, _, hS,
      List.mem_toFinset.mp hη⟩), (hnew S S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS hS).1, ?_⟩
    intro q' T' n' c' a' t' u' ηs' p' hr' hne
    rcases hw.adtRead_cases hr' with ⟨hnp', u₀', hr₀'⟩ | ⟨S', rfl, hS'⟩
    · rw [Finset.inter_comm]
      exact hmixed hnp' hr₀' hS
    · exact (hnew S S' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS hS').2
        (fun he => hne (by rw [he]))

/-- **In-place writes.** Overwriting a value with one keeping or dropping its lists. -/
theorem Env.ListsIn.write_kept {H : Finset Lifetime} {Ω Ω' : Env} {π : Path}
    {old new : Value} (h : Env.ListsIn H Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω') (hk : Value.ListsKept old new) : Env.ListsIn H Ω' := by
  obtain ⟨hold, hH⟩ := h.read hr
  obtain ⟨hnew, hsub⟩ := hk hold
  refine h.write hw hnew (hsub.trans hH) ?_
  intro η hη q T n c a t u ηs p hq hηs
  obtain ⟨S, T₀, n₀, c₀, a₀, t₀, u₀, ηs₀, p₀, hS, hm⟩ :=
    Value.mem_hiddenLists.mp (hsub hη)
  obtain ⟨pos, P⟩ := π
  have hr₀ : EnvRead Ω ⟨pos, P ++ S⟩ (.adt T₀ n₀ c₀ a₀ t₀ u₀ ηs₀ p₀) := hr.append hS
  by_cases hq' : q = ⟨pos, P ++ S⟩
  · subst hq'
    exact isPrefix_append ⟨pos, P⟩ S
  · exact absurd (List.mem_toFinset.mpr hm)
      (fun hm' => Lifetimes.not_mem_of_inter_empty ((h _ _ _ _ _ _ _ _ _ hq).2.2 _ _ _ _ _ _ _ _ _ hr₀
        (fun he => hq' he.symm)) (List.mem_toFinset.mpr hηs) hm')

/-- A write of a value without hidden lists keeps the hidden lists inside `H`. -/
theorem Env.ListsIn.write_empty {H : Finset Lifetime} {Ω Ω₁ : Env} {π : Path} {w : Value}
    (h : Env.ListsIn H Ω) (hw₁ : EnvWrite Ω π w Ω₁) (hwEmpty : w.hiddenLists = ∅) :
    Env.ListsIn H Ω₁ := by
  have hnil : ∀ {S T n c a t u ηs p}, Read w S (.adt T n c a t u ηs p) → ηs = [] := by
    intro S T n c a t u ηs p hS
    refine List.eq_nil_iff_forall_not_mem.mpr fun η hη => ?_
    have hm := Value.mem_hiddenLists.mpr ⟨S, T, n, c, a, t, u, ηs, p, hS, hη⟩
    rw [hwEmpty] at hm
    exact Finset.notMem_empty η hm
  refine h.write hw₁ (fun P P' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP hP' => ?_) ?_ ?_
  · rw [hnil hP, hnil hP']
    exact ⟨List.nodup_nil, fun _ => rfl⟩
  · rw [hwEmpty]
    exact Finset.empty_subset _
  · intro η hη
    rw [hwEmpty] at hη
    exact absurd hη (Finset.notMem_empty η)

/-- **Give-backs.** The content `old` of a borrow below `π_b` is given back, transformed into
    `new` keeping or dropping its lists, at `π_l`, after `π_b` was overwritten by a value
    without ADT. -/
theorem Env.ListsIn.giveBack {H : Finset Lifetime} {Ω Ω₁ Ω₂ : Env} {π_b ρ π_l : Path}
    {old w new : Value} (h : Env.ListsIn H Ω) (hr : EnvRead Ω ρ old) (hρ : π_b.IsPrefix ρ)
    (hw₁ : EnvWrite Ω π_b w Ω₁) (hwEmpty : w.hiddenLists = ∅)
    (hw₂ : EnvWrite Ω₁ π_l new Ω₂) (hk : Value.ListsKept old new) : Env.ListsIn H Ω₂ := by
  obtain ⟨hold, hH⟩ := h.read hr
  obtain ⟨hnew, hsub⟩ := hk hold
  have hnil : ∀ {S T n c a t u ηs p}, Read w S (.adt T n c a t u ηs p) → ηs = [] := by
    intro S T n c a t u ηs p hS
    refine List.eq_nil_iff_forall_not_mem.mpr fun η hη => ?_
    have hm := Value.mem_hiddenLists.mpr ⟨S, T, n, c, a, t, u, ηs, p, hS, hη⟩
    rw [hwEmpty] at hm
    exact Finset.notMem_empty η hm
  have h₁ : Env.ListsIn H Ω₁ := by
    refine h.write hw₁ (fun P P' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP hP' => ?_) ?_ ?_
    · rw [hnil hP, hnil hP']
      exact ⟨List.nodup_nil, fun _ => rfl⟩
    · rw [hwEmpty]
      exact Finset.empty_subset _
    · intro η hη
      rw [hwEmpty] at hη
      exact absurd hη (Finset.notMem_empty η)
  refine h₁.write hw₂ hnew (hsub.trans hH) ?_
  intro η hη q T n c a t u ηs p hq hηs
  exfalso
  obtain ⟨S, T₀, n₀, c₀, a₀, t₀, u₀, ηs₀, p₀, hS, hm⟩ :=
    Value.mem_hiddenLists.mp (hsub hη)
  obtain ⟨pos, P⟩ := ρ
  have hr₀ : EnvRead Ω ⟨pos, P ++ S⟩ (.adt T₀ n₀ c₀ a₀ t₀ u₀ ηs₀ p₀) := hr.append hS
  have hpre : π_b.IsPrefix ⟨pos, P ++ S⟩ :=
    ⟨hρ.1, hρ.2.trans (List.prefix_append _ _)⟩
  rcases hw₁.adtRead_cases hq with ⟨hnp, u₁, hq₀⟩ | ⟨S', -, hS'⟩
  · have hne : (⟨pos, P ++ S⟩ : Path) ≠ q := fun he => hnp (he ▸ hpre)
    exact Lifetimes.not_mem_of_inter_empty ((h _ _ _ _ _ _ _ _ _ hq₀).2.2 _ _ _ _ _ _ _ _ _ hr₀ hne)
      (List.mem_toFinset.mpr hηs) (List.mem_toFinset.mpr hm)
  · rw [hnil hS'] at hηs
    cases hηs

end BorrowCheck.LLBCA

end
