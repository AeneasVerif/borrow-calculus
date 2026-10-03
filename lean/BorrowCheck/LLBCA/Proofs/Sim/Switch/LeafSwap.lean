/-
  Replacing one literal leaf along an owned or shared-loan spine.

  The symbolic SWITCH refines the observed tagged literal of the switched place
  in place. `LeafSwap D a b v v'` relates a value to the same value in which at
  most one occurrence of the leaf `a` is replaced by `b`; the occurrence is
  reached through boxes, mutable borrows, fake mutable loans, shared loans,
  pending reserved loans, tuple fields and constructor-application fields,
  exactly the nodes BC's access can traverse physically. Reads, well-formedness,
  layout compatibility and shared typing transport along the relation.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Switch.ExpandSymbInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- One literal leaf `a` replaced by `b` along a spine. Reserved loans and
    constructor applications record the BC compatibility of their two images,
    which does not follow from the child's alone. -/
inductive LeafSwap (D : BC.DeclCtx) (a b : Value) : Value → Value → Prop where
  | refl {v : Value} : LeafSwap D a b v v
  | here : LeafSwap D a b a b
  | box {x y : Value} : LeafSwap D a b x y → LeafSwap D a b (.box x) (.box y)
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value}
      {x y : Value} :
      LeafSwap D a b x y →
      LeafSwap D a b (.mutBorrow ℓ α₀ α τ_p x) (.mutBorrow ℓ α₀ α τ_p y)
  | fakeMutLoan {α : Option Lifetime} {x y : Value} :
      LeafSwap D a b x y → LeafSwap D a b (.fakeMutLoan α x) (.fakeMutLoan α y)
  | shrLoan {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {x y : Value} :
      LeafSwap D a b x y → LeafSwap D a b (.shrLoan vis ℓ α x) (.shrLoan vis ℓ α y)
  | resLoan {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ_f : BC.Value} {τs : List BC.Value} {vis : Bool} {x y : Value} :
      LeafSwap D a b x y →
      BC.Compat D (Value.resLoan true ℓ α₀ α τ_p x vis β₀ β τ_f τs).toBC
        (Value.resLoan true ℓ α₀ α τ_p y vis β₀ β τ_f τs).toBC →
      LeafSwap D a b (.resLoan true ℓ α₀ α τ_p x vis β₀ β τ_f τs)
        (.resLoan true ℓ α₀ α τ_p y vis β₀ β τ_f τs)
  | tuple {vs ws : List Value} {i : Nat} {x y : Value} :
      vs[i]? = some x → ws = vs.set i y → LeafSwap D a b x y →
      LeafSwap D a b (.tuple vs) (.tuple ws)
  | adt {T : String} {n : Nat} {αs : Option (List (Option Lifetime))}
      {τs : List BC.Value} {vs ws : List Value} {i : Nat} {x y : Value} :
      vs[i]? = some x → ws = vs.set i y → LeafSwap D a b x y →
      BC.Compat D (Value.adt T n true αs τs vs).toBC (Value.adt T n true αs τs ws).toBC →
      LeafSwap D a b (.adt T n true αs τs vs) (.adt T n true αs τs ws)

/-- The nodes a `LeafSwap` may traverse. -/
def Value.IsSwapSpine : Value → Prop
  | .box _ | .mutBorrow .. | .fakeMutLoan .. | .shrLoan .. | .tuple _ => True
  | .resLoan true .. => True
  | .adt _ _ true .. => True
  | _ => False

namespace LeafSwap

variable {D : BC.DeclCtx} {a b : Value}

private theorem set_getElem_compat {vs : List Value} {i : Nat} {x y : Value}
    (hget : vs[i]? = some x) (hxy : BC.Compat D x.toBC y.toBC) :
    ∀ j (hj : j < (vs.map Value.toBC).length),
      BC.Compat D (vs.map Value.toBC)[j]
        (((vs.set i y).map Value.toBC)[j]'(by simpa using hj)) := by
  intro j hj
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
  simp only [List.getElem_map, List.getElem_set]
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    rw [he]
    exact hxy
  · simp only [hij, if_false]
    exact .refl rfl

/-- Layout compatibility of the two sides. -/
theorem compat (hab : BC.Compat D a.toBC b.toBC) {v v' : Value}
    (h : LeafSwap D a b v v') : BC.Compat D v.toBC v'.toBC := by
  induction h with
  | refl => exact .refl rfl
  | here => exact hab
  | box _ ih =>
      simp only [Value.toBC]
      exact .box rfl rfl ih
  | mutBorrow _ ih =>
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl rfl) ih
  | fakeMutLoan _ ih =>
      simp only [Value.toBC]
      exact .mutLoan rfl (.symm (.mutLoan rfl (.symm ih)))
  | @shrLoan vis ℓ α x y _ ih =>
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact ih
      | true =>
          simp only [Value.toBC]
          exact .shrLoan rfl (.symm (.shrLoan rfl (.symm ih)))
  | resLoan _ hc _ => exact hc
  | tuple hget hws _ ih =>
      subst hws
      simp only [Value.toBC]
      exact .tuple rfl rfl (by simp) (set_getElem_compat hget ih)
  | adt _ _ _ hc _ => exact hc

theorem symm {v v' : Value} (h : LeafSwap D a b v v') : LeafSwap D b a v' v := by
  induction h with
  | refl => exact .refl
  | here => exact .here
  | box _ ih => exact .box ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | fakeMutLoan _ ih => exact .fakeMutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | resLoan _ hc ih => exact .resLoan ih (.symm hc)
  | @tuple vs ws i x y hget hws _ ih =>
      subst hws
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      refine .tuple (List.getElem?_set_self hi) ?_ ih
      rw [List.set_set, ← he, List.set_getElem_self]
  | @adt T n αs τs vs ws i x y hget hws _ hc ih =>
      subst hws
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hback : vs = (vs.set i y).set i x := by
        rw [List.set_set, ← he, List.set_getElem_self]
      exact .adt (List.getElem?_set_self hi) hback ih (.symm hc)

private theorem childAt_box {x c : Value} :
    ∀ {e : PathElem}, (Value.box x).childAt e = some c → e = .deref ∧ c = x
  | .deref, h => ⟨rfl, (Option.some.inj h).symm⟩
  | .loan, h | .bot, h | .var, h | .cycle, h | .field _, h | .ifThenElse, h => by
      simp [Value.childAt] at h

private theorem childAt_mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ : BC.Value} {x c : Value} :
    ∀ {e : PathElem}, (Value.mutBorrow ℓ α₀ α τ x).childAt e = some c → e = .deref ∧ c = x
  | .deref, h => ⟨rfl, (Option.some.inj h).symm⟩
  | .loan, h | .bot, h | .var, h | .cycle, h | .field _, h | .ifThenElse, h => by
      simp [Value.childAt] at h

private theorem childAt_fakeMutLoan {α : Option Lifetime} {x c : Value} :
    ∀ {e : PathElem}, (Value.fakeMutLoan α x).childAt e = some c → e = .loan ∧ c = x
  | .loan, h => ⟨rfl, (Option.some.inj h).symm⟩
  | .deref, h | .bot, h | .var, h | .cycle, h | .field _, h | .ifThenElse, h => by
      simp [Value.childAt] at h

private theorem childAt_shrLoan {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {x c : Value} :
    ∀ {e : PathElem}, (Value.shrLoan vis ℓ α x).childAt e = some c → e = .loan ∧ c = x
  | .loan, h => ⟨rfl, (Option.some.inj h).symm⟩
  | .deref, h | .bot, h | .var, h | .cycle, h | .field _, h | .ifThenElse, h => by
      simp [Value.childAt] at h

private theorem childAt_resLoan {res : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value} {vis : Bool}
    {x c : Value} :
    ∀ {e : PathElem}, (Value.resLoan res ℓ α₀ α τ_p x vis β₀ β τ_f τs).childAt e = some c →
      e = .loan ∧ c = x
  | .loan, h => ⟨rfl, (Option.some.inj h).symm⟩
  | .deref, h | .bot, h | .var, h | .cycle, h | .field _, h | .ifThenElse, h => by
      simp [Value.childAt] at h

private theorem childAt_tuple {vs : List Value} {c : Value} :
    ∀ {e : PathElem}, (Value.tuple vs).childAt e = some c →
      ∃ j, e = .field j ∧ vs[j]? = some c
  | .field j, h => ⟨j, rfl, h⟩
  | .deref, h | .loan, h | .bot, h | .var, h | .cycle, h | .ifThenElse, h => by
      simp [Value.childAt] at h

private theorem childAt_adt {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {c : Value} :
    ∀ {e : PathElem}, (Value.adt T n cons αs τs vs).childAt e = some c →
      ∃ j, e = .field j ∧ vs[j]? = some c
  | .field j, h => ⟨j, rfl, h⟩
  | .deref, h | .loan, h | .bot, h | .var, h | .cycle, h | .ifThenElse, h => by
      simp [Value.childAt] at h

private theorem set_child {vs : List Value} {i j : Nat} {x y c : Value}
    (hget : vs[i]? = some x) (hj : vs[j]? = some c) :
    (i = j ∧ c = x ∧ (vs.set i y)[j]? = some y) ∨ (vs.set i y)[j]? = some c := by
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hget
  by_cases hij : i = j
  · subst hij
    rw [hget] at hj
    cases hj
    exact Or.inl ⟨rfl, rfl, List.getElem?_set_self hi⟩
  · right
    rw [List.getElem?_set_ne hij]
    exact hj

variable {qa qb : Option (SymbolId × Bool)} {la lb : Literal}

/-- A child of the left side is related to the corresponding child of the
    right side. -/
theorem childAt {v v' c : Value} {e : PathElem}
    (hs : LeafSwap D (.lit qa la) (.lit qb lb) v v') (hc : v.childAt e = some c) :
    ∃ c', v'.childAt e = some c' ∧ LeafSwap D (.lit qa la) (.lit qb lb) c c' := by
  cases hs with
  | refl => exact ⟨c, hc, .refl⟩
  | here => simp [Value.childAt] at hc
  | box hs =>
      obtain ⟨rfl, rfl⟩ := childAt_box hc
      exact ⟨_, rfl, hs⟩
  | mutBorrow hs =>
      obtain ⟨rfl, rfl⟩ := childAt_mutBorrow hc
      exact ⟨_, rfl, hs⟩
  | fakeMutLoan hs =>
      obtain ⟨rfl, rfl⟩ := childAt_fakeMutLoan hc
      exact ⟨_, rfl, hs⟩
  | shrLoan hs =>
      obtain ⟨rfl, rfl⟩ := childAt_shrLoan hc
      exact ⟨_, rfl, hs⟩
  | resLoan hs _ =>
      obtain ⟨rfl, rfl⟩ := childAt_resLoan hc
      exact ⟨_, rfl, hs⟩
  | tuple hget hws hs =>
      subst hws
      obtain ⟨j, rfl, hj⟩ := childAt_tuple hc
      rcases set_child hget hj with ⟨rfl, rfl, hset⟩ | hset
      · exact ⟨_, hset, hs⟩
      · exact ⟨c, hset, .refl⟩
  | adt hget hws hs _ =>
      subst hws
      obtain ⟨j, rfl, hj⟩ := childAt_adt hc
      rcases set_child hget hj with ⟨rfl, rfl, hset⟩ | hset
      · exact ⟨_, hset, hs⟩
      · exact ⟨c, hset, .refl⟩

/-- Reads transport forwards along the relation. -/
theorem read {v v' : Value} (hs : LeafSwap D (.lit qa la) (.lit qb lb) v v')
    {P : PathElems} {r : Value} (h : Read v P r) :
    ∃ r', Read v' P r' ∧ LeafSwap D (.lit qa la) (.lit qb lb) r r' := by
  induction P generalizing v v' with
  | nil =>
      have he := h.det (.base rfl rfl)
      subst he
      exact ⟨v', .base rfl rfl, hs⟩
  | cons e P ih =>
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
      obtain ⟨c', hc', hs'⟩ := hs.childAt hc
      obtain ⟨r', hr', hsr⟩ := ih hs' hr
      exact ⟨r', Read.cons_iff.mpr ⟨c', hc', hr'⟩, hsr⟩

/-- Reads transport backwards along the relation. -/
theorem read_back {v v' : Value} (hs : LeafSwap D (.lit qa la) (.lit qb lb) v v')
    {P : PathElems} {r' : Value} (h : Read v' P r') :
    ∃ r, Read v P r ∧ LeafSwap D (.lit qa la) (.lit qb lb) r r' := by
  obtain ⟨r, hr, hs'⟩ := hs.symm.read h
  exact ⟨r, hr, hs'.symm⟩

/-- Environment reads transport forwards when one binding is swapped. -/
theorem envRead {Ω : Env} {i : Nat} {root out : Value}
    (hl : Ω.lookup i = some root) (hs : LeafSwap D (.lit qa la) (.lit qb lb) root out)
    {π : Path} {r : Value} (h : EnvRead Ω π r) :
    ∃ r', EnvRead (Ω.update i out) π r' ∧ LeafSwap D (.lit qa la) (.lit qb lb) r r' := by
  cases h with
  | base hlook hread =>
      by_cases hi : i = π.pos
      · subst hi
        rw [hl] at hlook
        cases hlook
        obtain ⟨r', hr', hsr⟩ := hs.read hread
        exact ⟨r', .base (Env.lookup_update_self hl) hr', hsr⟩
      · exact ⟨r, .base ((Env.lookup_update_ne hi).trans hlook) hread, .refl⟩

/-- Environment reads transport backwards when one binding is swapped. -/
theorem envRead_back {Ω : Env} {i : Nat} {root out : Value}
    (hl : Ω.lookup i = some root) (hs : LeafSwap D (.lit qa la) (.lit qb lb) root out)
    {π : Path} {r' : Value} (h : EnvRead (Ω.update i out) π r') :
    ∃ r, EnvRead Ω π r ∧ LeafSwap D (.lit qa la) (.lit qb lb) r r' := by
  cases h with
  | base hlook hread =>
      by_cases hi : i = π.pos
      · subst hi
        rw [Env.lookup_update_self hl] at hlook
        cases hlook
        obtain ⟨r, hr, hsr⟩ := hs.read_back hread
        exact ⟨r, .base hl hr, hsr⟩
      · rw [Env.lookup_update_ne hi] at hlook
        exact ⟨r', .base hlook hread, .refl⟩

/-! ### Inversions -/

theorem eq_of_target {r r' : Value} (hs : LeafSwap D (.lit qa la) (.lit qb lb) r r')
    (hn : ¬ r'.IsSwapSpine) (hb : r' ≠ .lit qb lb) : r = r' := by
  cases hs with
  | refl => rfl
  | here => exact (hb rfl).elim
  | box _ | mutBorrow _ | fakeMutLoan _ | shrLoan _ | resLoan _ _ | tuple _ _ _
  | adt _ _ _ _ => exact (hn trivial).elim

theorem eq_of_source {r r' : Value} (hs : LeafSwap D (.lit qa la) (.lit qb lb) r r')
    (hn : ¬ r.IsSwapSpine) (ha : r ≠ .lit qa la) : r = r' :=
  (hs.symm.eq_of_target hn ha).symm

theorem mutBorrow_target {r c' : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ : BC.Value}
    (hs : LeafSwap D (.lit qa la) (.lit qb lb) r (.mutBorrow ℓ α₀ α τ c')) :
    ∃ c, r = .mutBorrow ℓ α₀ α τ c := by
  cases hs with
  | refl => exact ⟨c', rfl⟩
  | mutBorrow _ => exact ⟨_, rfl⟩

theorem mutBorrow_source {c r' : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ : BC.Value}
    (hs : LeafSwap D (.lit qa la) (.lit qb lb) (.mutBorrow ℓ α₀ α τ c) r') :
    ∃ c', r' = .mutBorrow ℓ α₀ α τ c' :=
  hs.symm.mutBorrow_target

theorem resLoan_target {r c' : Value} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value}
    (hs : LeafSwap D (.lit qa la) (.lit qb lb) r
      (.resLoan res ℓ α₀ α τ_p c' vis β₀ β τ_f τs)) :
    ∃ c, r = .resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs := by
  cases hs with
  | refl => exact ⟨c', rfl⟩
  | resLoan _ _ => exact ⟨_, rfl⟩

theorem resLoan_source {c r' : Value} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value}
    (hs : LeafSwap D (.lit qa la) (.lit qb lb)
      (.resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs) r') :
    ∃ c', r' = .resLoan res ℓ α₀ α τ_p c' vis β₀ β τ_f τs :=
  hs.symm.resLoan_target

theorem shrLoan_target {r c' : Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (hs : LeafSwap D (.lit qa la) (.lit qb lb) r (.shrLoan vis ℓ α c')) :
    ∃ c, r = .shrLoan vis ℓ α c ∧ LeafSwap D (.lit qa la) (.lit qb lb) c c' := by
  cases hs with
  | refl => exact ⟨c', rfl, .refl⟩
  | shrLoan hs => exact ⟨_, rfl, hs⟩

theorem shrLoan_source {c r' : Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (hs : LeafSwap D (.lit qa la) (.lit qb lb) (.shrLoan vis ℓ α c) r') :
    ∃ c', r' = .shrLoan vis ℓ α c' ∧ LeafSwap D (.lit qa la) (.lit qb lb) c c' := by
  obtain ⟨c', he, hs'⟩ := hs.symm.shrLoan_target
  exact ⟨c', he, hs'.symm⟩

/-! ### Well-formedness -/

/-- Well-formedness transports along the relation, given that of the new leaf. -/
theorem wellFormed {Δ : TyVarCtx} {Γ : LftCtx} (hab : BC.Compat D a.toBC b.toBC)
    (hbw : ∀ (Α : BC.LftSet) (ad : Bool), b.WellFormed D Δ Γ Α ad)
    {v v' : Value} (h : LeafSwap D a b v v') :
    ∀ {Α : BC.LftSet} {ad : Bool}, v.WellFormed D Δ Γ Α ad → v'.WellFormed D Δ Γ Α ad := by
  induction h with
  | refl => exact fun hw => hw
  | here => exact fun _ => hbw _ _
  | box _ ih =>
      intro Α ad hw
      simp only [Value.WellFormed] at hw ⊢
      exact ih hw
  | mutBorrow hs ih =>
      intro Α ad hw
      simp only [Value.WellFormed] at hw ⊢
      exact ⟨hw.1, .trans (.symm (hs.compat hab)) hw.2.1, ih hw.2.2.1, hw.2.2.2⟩
  | fakeMutLoan _ ih =>
      intro Α ad hw
      simp only [Value.WellFormed] at hw ⊢
      exact ih hw
  | shrLoan _ ih =>
      intro Α ad hw
      simp only [Value.WellFormed] at hw ⊢
      exact ⟨hw.1, ih hw.2⟩
  | resLoan hs _ ih =>
      intro Α ad hw
      simp only [Value.WellFormed] at hw ⊢
      obtain ⟨h1, h2, h3, hc, hcomp, hpf, hseq, -, hvis, h4, h5, h6⟩ := hw
      exact ⟨h1, h2, h3, ih hc, .trans (.symm (hs.compat hab)) hcomp, hpf, hseq,
        fun h => absurd h (by decide), hvis, h4, h5, h6⟩
  | @tuple vs ws i x y hget hws _ ih =>
      subst hws
      intro Α ad hw
      simp only [Value.WellFormed] at hw ⊢
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      exact Values.WellFormed.set hw hi (ih (he ▸ Values.WellFormed.get hw i hi))
  | @adt T n αs τs vs ws i x y hget hws hs _ ih =>
      subst hws
      intro Α ad hw
      simp only [Value.WellFormed] at hw ⊢
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      obtain ⟨⟨T_d, hT, hcons, hαs, hlen, hn, hf⟩, hvs, hτs⟩ := hw
      refine ⟨⟨T_d, hT, hcons, hαs, hlen, hn, ?_⟩,
        Values.WellFormed.set hvs hi (ih (he ▸ Values.WellFormed.get hvs i hi)), hτs⟩
      intro τf hτf
      obtain ⟨hl, hc, -⟩ := hf τf hτf
      refine ⟨by simpa using hl, ?_, fun h => absurd h (by decide)⟩
      intro k hk hk'
      by_cases hik : i = k
      · subst hik
        have hck := hc i hi hk'
        simp only [List.getElem_set_self]
        rw [he] at hck
        exact .trans (.symm (hs.compat hab)) hck
      · simp only [List.getElem_set_ne hik]
        exact hc k (by simpa using hk) hk'

/-! ### Shared typing -/

variable {qa qb : Option (SymbolId × Bool)} {la lb : Literal}

private theorem vt_child {Δ : TyVarCtx} {Γ : LftCtx} {x : Value} {τ : BC.Value}
    (hp : SharedSubtypeVT D Δ Γ x τ)
    (ih : ∀ {x' : Value}, LeafSwap D (.lit qa la) (.lit qb lb) x x' →
      (x.IsSwapSpine ∨ x = .lit qa la) → SharedSubtypeVT D Δ Γ x' τ)
    {x' : Value} (hs : LeafSwap D (.lit qa la) (.lit qb lb) x x') :
    SharedSubtypeVT D Δ Γ x' τ := by
  by_cases hc : x.IsSwapSpine ∨ x = .lit qa la
  · exact ih hs hc
  · obtain rfl := hs.eq_of_source (fun h => hc (Or.inl h)) (fun h => hc (Or.inr h))
    exact hp

private theorem sharedSubtypeVT_aux {Δ : TyVarCtx}
    (hab : BC.Compat D (Value.lit qa la).toBC (Value.lit qb lb).toBC)
    (hvt : ∀ {Γ : LftCtx} {τ : BC.Value}, SharedSubtypeVT D Δ Γ (.lit qa la) τ →
      SharedSubtypeVT D Δ Γ (.lit qb lb) τ)
    {Γ : LftCtx} {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {v' : Value}, LeafSwap D (.lit qa la) (.lit qb lb) v v' →
      (v.IsSwapSpine ∨ v = .lit qa la) → SharedSubtypeVT D Δ Γ v' τ := by
  induction h with
  | lit hv hτ hss =>
      intro v' hs _
      subst hv
      cases hs with
      | refl => exact .lit rfl hτ hss
      | here => exact hvt (.lit rfl hτ hss)
  | symbolicElim hv hτ hp =>
      intro v' hs _
      subst hv
      cases hs with
      | refl => exact .symbolicElim rfl hτ hp
      | here => exact hvt (.symbolicElim rfl hτ hp)
  | symbolicSubtype hv hτ hp =>
      intro v' hs _
      subst hv
      cases hs with
      | refl => exact .symbolicSubtype rfl hτ hp
      | here => exact hvt (.symbolicSubtype rfl hτ hp)
  | var hv | cyclicMutBorrow hv | deadMutBorrow hv | deadMutBorrowSkip hv | shrBorrow hv
  | deadShrBorrow hv | deadShrBorrowSkip hv | mutLoan hv | virtualMutLoan hv
  | cyclicMutLoan hv | virtualMutLoanSkip hv | resBorrow hv | cyclicResBorrow hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | cyclicResLoan hv
  | activatedResLoan hv | activatedResLoanSkip hv | botBot hv | botEnter hv
  | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro v' _ hsp
      subst hv
      simp [Value.IsSwapSpine] at hsp
  | mutBorrow hv hτ hge hcompat hp ih =>
      intro v' hs _
      subst hv
      cases hs with
      | refl => exact .mutBorrow rfl hτ hge hcompat hp
      | mutBorrow hs => exact .mutBorrow rfl hτ hge hcompat (vt_child hp ih hs)
  | fakeMutLoan hv hτ hle hp ih =>
      intro v' hs _
      subst hv
      cases hs with
      | refl => exact .fakeMutLoan rfl hτ hle hp
      | fakeMutLoan hs => exact .fakeMutLoan rfl hτ hle (vt_child hp ih hs)
  | fakeMutLoanSkip hv hp ih =>
      intro v' hs _
      subst hv
      cases hs with
      | refl => exact .fakeMutLoanSkip rfl hp
      | fakeMutLoan hs => exact .fakeMutLoanSkip rfl (vt_child hp ih hs)
  | shrLoan hv hτ hp ih =>
      intro v' hs _
      subst hv
      cases hs with
      | refl => exact .shrLoan rfl hτ hp
      | shrLoan hs => exact .shrLoan rfl hτ (vt_child hp ih hs)
  | shrLoanLeft hv hp ih =>
      intro v' hs _
      subst hv
      cases hs with
      | refl => exact .shrLoanLeft rfl hp
      | shrLoan hs => exact .shrLoanLeft rfl (vt_child hp ih hs)
  | resLoan hv hge hle hcompat hp hmem hss ih =>
      intro v' hs _
      subst hv
      cases hs with
      | refl => exact .resLoan rfl hge hle hcompat hp hmem hss
      | resLoan hs _ => exact .resLoan rfl hge hle hcompat (vt_child hp ih hs) hmem hss
  | box hv hτ hp ih =>
      intro v' hs _
      subst hv
      cases hs with
      | refl => exact .box rfl hτ hp
      | box hs => exact .box rfl hτ (vt_child hp ih hs)
  | tuple hv hτ hlen hall ih =>
      intro v' hs _
      subst hv
      cases hs with
      | refl => exact .tuple rfl hτ hlen hall
      | @tuple _ _ j x y hget hws hs =>
          subst hws
          obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hget
          refine .tuple rfl hτ (by simpa using hlen) ?_
          intro k hk
          by_cases hjk : j = k
          · subst hjk
            simp only [List.getElem_set_self]
            exact vt_child (hall j hj) (ih j hj) (he ▸ hs)
          · simp only [List.getElem_set_ne hjk]
            exact hall k (by simpa using hk)
  | adt hv hτ hT hαlen hlenτ hcompτ hn hτf hlen hall ih =>
      intro v' hs _
      subst hv
      cases hs with
      | refl => exact .adt rfl hτ hT hαlen hlenτ hcompτ hn hτf hlen hall
      | @adt _ _ _ _ _ _ j x y hget hws hs _ =>
          subst hws
          obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hget
          refine .adt rfl hτ hT hαlen hlenτ hcompτ hn hτf (by simpa using hlen) ?_
          intro k hk hk'
          by_cases hjk : j = k
          · subst hjk
            simp only [List.getElem_set_self]
            exact vt_child (hall j hj hk') (ih j hj hk') (he ▸ hs)
          · simp only [List.getElem_set_ne hjk]
            exact hall k (by simpa using hk) hk'
  | cons hv hτ hlenτ hcompτ hlen hall ih =>
      intro v' hs _
      subst hv
      cases hs with
      | refl => exact .cons rfl hτ hlenτ hcompτ hlen hall
      | @adt _ _ _ _ _ _ j x y hget hws hs _ =>
          subst hws
          obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hget
          refine .cons rfl hτ hlenτ hcompτ (by simpa using hlen) ?_
          intro k hk
          by_cases hjk : j = k
          · subst hjk
            simp only [List.getElem_set_self]
            exact vt_child (hall j hj) (ih j hj) (he ▸ hs)
          · simp only [List.getElem_set_ne hjk]
            exact hall k (by simpa using hk)
  | resBorrowDeadRight hτ _ ih =>
      intro v' hs hsp
      exact .resBorrowDeadRight hτ (ih hs hsp)
  | resLoanDeadRight hτ hdead hc₁ hc₂ _ ih =>
      intro v' hs hsp
      exact .resLoanDeadRight hτ hdead hc₁ hc₂ (ih hs hsp)
  | mutLoanRight hτ _ ih =>
      intro v' hs hsp
      exact .mutLoanRight hτ (ih hs hsp)
  | shrLoanRight hτ _ ih =>
      intro v' hs hsp
      exact .shrLoanRight hτ (ih hs hsp)
  | bot hτ hcompat =>
      intro v' hs _
      exact .bot hτ (.trans (.symm (hs.compat hab)) hcompat)
  | mutBorrowDeadRight hτ hdead hcompat =>
      intro v' hs _
      exact .mutBorrowDeadRight hτ hdead (.trans (.symm (hs.compat hab)) hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      intro v' hs _
      exact .shrBorrowDeadRight hτ hdead (.trans (.symm (hs.compat hab)) hcompat)

/-- Shared typing transports along the relation, given that of the new leaf. -/
theorem sharedSubtypeVT {Δ : TyVarCtx}
    (hab : BC.Compat D (Value.lit qa la).toBC (Value.lit qb lb).toBC)
    (hvt : ∀ {Γ : LftCtx} {τ : BC.Value}, SharedSubtypeVT D Δ Γ (.lit qa la) τ →
      SharedSubtypeVT D Δ Γ (.lit qb lb) τ)
    {Γ : LftCtx} {v v' : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ v τ)
    (hs : LeafSwap D (.lit qa la) (.lit qb lb) v v') : SharedSubtypeVT D Δ Γ v' τ :=
  vt_child h (fun hs' hc => sharedSubtypeVT_aux hab hvt h hs' hc) hs

/-! ### Place evaluation -/

/-- Place evaluation transports along a swap of the environment, provided the
    shared loans it may jump to are related and the cyclic owners it may jump to
    are unchanged. -/
theorem placeEval {Γ : LftCtx} {Ω Ω' : Env}
    (hloan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.shrLoan vis ℓ α v) →
      ∃ v', EnvRead Ω' π (.shrLoan vis ℓ α v') ∧ LeafSwap D (.lit qa la) (.lit qb lb) v v')
    (hcyc : ∀ {π : Path} {ℓ : LoanId} {β : Option Lifetime} {τ_p τ_c : BC.Value} {v : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ β τ_p τ_c v) →
      EnvRead Ω' π (.cyclicMutBorrow ℓ β τ_p τ_c v))
    (hres : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value} {v : Value},
      EnvRead Ω π (.cyclicResLoan vis ℓ β₀ β τ_f τs v) →
      EnvRead Ω' π (.cyclicResLoan vis ℓ β₀ β τ_f τs v))
    {pre π' : Path} {v w : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω pre v P k w π') :
    ∀ {v' : Value}, LeafSwap D (.lit qa la) (.lit qb lb) v v' →
      ∃ w', PlaceEval Γ Ω' pre v' P k w' π' ∧ LeafSwap D (.lit qa la) (.lit qb lb) w w' := by
  induction h with
  | base hP hv =>
      intro v' hs
      subst hv
      exact ⟨v', .base hP rfl, hs⟩
  | ifThenElse hv _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨w', hw', hsw⟩ := ih .refl
          exact ⟨w', .ifThenElse rfl hw', hsw⟩
  | derefBox hv hP _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨w', hw', hsw⟩ := ih .refl
          exact ⟨w', .derefBox rfl hP hw', hsw⟩
      | box hs =>
          obtain ⟨w', hw', hsw⟩ := ih hs
          exact ⟨w', .derefBox rfl hP hw', hsw⟩
  | derefMutBorrow hv hP hk _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨w', hw', hsw⟩ := ih .refl
          exact ⟨w', .derefMutBorrow rfl hP hk hw', hsw⟩
      | mutBorrow hs =>
          obtain ⟨w', hw', hsw⟩ := ih hs
          exact ⟨w', .derefMutBorrow rfl hP hk hw', hsw⟩
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨w', hw', hsw⟩ := ih .refl
          exact ⟨w', .derefMutBorrowDerefCapa rfl hP hk hle hw', hsw⟩
      | mutBorrow hs =>
          obtain ⟨w', hw', hsw⟩ := ih hs
          exact ⟨w', .derefMutBorrowDerefCapa rfl hP hk hle hw', hsw⟩
  | derefShrBorrow hv hl hPk hk _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨vl', hl', hsl⟩ := hloan hl
          obtain ⟨w', hw', hsw⟩ := ih hsl
          exact ⟨w', .derefShrBorrow rfl hl' hPk hk hw', hsw⟩
  | enterDeadMutBorrow hv hk _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨w', hw', hsw⟩ := ih .refl
          exact ⟨w', .enterDeadMutBorrow rfl hk hw', hsw⟩
  | enterDeadShrBorrow hv hk _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨w', hw', hsw⟩ := ih .refl
          exact ⟨w', .enterDeadShrBorrow rfl hk hw', hsw⟩
  | enterSharedLoan hv hk _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨w', hw', hsw⟩ := ih .refl
          exact ⟨w', .enterSharedLoan rfl hk hw', hsw⟩
      | shrLoan hs =>
          obtain ⟨w', hw', hsw⟩ := ih hs
          exact ⟨w', .enterSharedLoan rfl hk hw', hsw⟩
  | enterVirtualMutLoan hv hk _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨w', hw', hsw⟩ := ih .refl
          exact ⟨w', .enterVirtualMutLoan rfl hk hw', hsw⟩
  | enterFakeMutLoan hv _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨w', hw', hsw⟩ := ih .refl
          exact ⟨w', .enterFakeMutLoan rfl hw', hsw⟩
      | fakeMutLoan hs =>
          obtain ⟨w', hw', hsw⟩ := ih hs
          exact ⟨w', .enterFakeMutLoan rfl hw', hsw⟩
  | cyclicMutLoan hv hb _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨w', hw', hsw⟩ := ih .refl
          exact ⟨w', .cyclicMutLoan rfl (hcyc hb) hw', hsw⟩
  | enterVirtualBottom hv _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨w', hw', hsw⟩ := ih .refl
          exact ⟨w', .enterVirtualBottom rfl hw', hsw⟩
  | enterActivatedResBorrow hv _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨w', hw', hsw⟩ := ih .refl
          exact ⟨w', .enterActivatedResBorrow rfl hw', hsw⟩
  | cyclicResBorrow hv hP hk hl _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨w', hw', hsw⟩ := ih .refl
          exact ⟨w', .cyclicResBorrow rfl hP hk (hres hl) hw', hsw⟩
  | enterReservedLoan hv hk _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨w', hw', hsw⟩ := ih .refl
          exact ⟨w', .enterReservedLoan rfl hk hw', hsw⟩
      | resLoan hs _ =>
          obtain ⟨w', hw', hsw⟩ := ih hs
          exact ⟨w', .enterReservedLoan rfl hk hw', hsw⟩
  | enterActivatedResLoan hv _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨w', hw', hsw⟩ := ih .refl
          exact ⟨w', .enterActivatedResLoan rfl hw', hsw⟩
  | fieldTuple hv hget hP _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨w', hw', hsw⟩ := ih .refl
          exact ⟨w', .fieldTuple rfl hget hP hw', hsw⟩
      | tuple hget' hws hs =>
          subst hws
          rcases set_child hget' hget with ⟨rfl, rfl, hset⟩ | hset
          · obtain ⟨w', hw', hsw⟩ := ih hs
            exact ⟨w', .fieldTuple rfl hset hP hw', hsw⟩
          · obtain ⟨w', hw', hsw⟩ := ih .refl
            exact ⟨w', .fieldTuple rfl hset hP hw', hsw⟩
  | fieldAdt hv hget hP _ ih =>
      intro v' hs
      subst hv
      cases hs with
      | refl =>
          obtain ⟨w', hw', hsw⟩ := ih .refl
          exact ⟨w', .fieldAdt rfl hget hP hw', hsw⟩
      | adt hget' hws hs _ =>
          subst hws
          rcases set_child hget' hget with ⟨rfl, rfl, hset⟩ | hset
          · obtain ⟨w', hw', hsw⟩ := ih hs
            exact ⟨w', .fieldAdt rfl hset hP hw', hsw⟩
          · obtain ⟨w', hw', hsw⟩ := ih .refl
            exact ⟨w', .fieldAdt rfl hset hP hw', hsw⟩

end LeafSwap

end BorrowCheck.LLBCA

end
