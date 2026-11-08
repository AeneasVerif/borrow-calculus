module

public import BorrowCheck.BC.Lifetime

/-!
# Lifetimes of types: free and bound lifetimes

Basic facts about `LftVar` and the coercion `Option Lifetime → Option LftVar`.

The coercion `Option Lifetime → Option LftVar` elaborates through Lean's monad
lift, as `x >>= fun a => pure (LftVar.free a)`, which `simp` normalizes to
`x.bind fun a => some (LftVar.free a)`. Both are rewritten to `LftVar.ofOpt x`
(displayed `↑x`), the simp normal form used by the proofs.
-/

@[expose] public section

namespace BorrowCheck.BC

@[simp] theorem LftVar.ofOpt_none : LftVar.ofOpt none = none := rfl

@[simp] theorem LftVar.ofOpt_some (α : Lifetime) :
    LftVar.ofOpt (some α) = some (.free α) := rfl

@[simp] theorem LftVar.bind_free_eq_ofOpt (a : Option Lifetime) :
    (a.bind fun α => some (LftVar.free α)) = LftVar.ofOpt a := by
  cases a with
  | none => rfl
  | some α => rfl

@[simp] theorem LftVar.monadLift_eq_ofOpt (a : Option Lifetime) :
    (a >>= fun α => pure (LftVar.free α)) = LftVar.ofOpt a := by
  cases a with
  | none => rfl
  | some α => rfl

@[simp] theorem LftVar.ofOpt_inj {a b : Option Lifetime} :
    LftVar.ofOpt a = LftVar.ofOpt b ↔ a = b := by
  constructor
  · intro h
    cases a with
    | none => cases b with
      | none => rfl
      | some β => cases h
    | some α => cases b with
      | none => cases h
      | some β => cases h; rfl
  · intro h
    rw [h]

@[simp] theorem LftVar.monadLift_inj {a b : Option Lifetime} :
    ((a >>= fun α => pure (LftVar.free α)) = (b >>= fun α => pure (LftVar.free α))) ↔
      a = b := by
  rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj]

@[simp] theorem LftVar.map_ofOpt_inj {as bs : List (Option Lifetime)} :
    as.map LftVar.ofOpt = bs.map LftVar.ofOpt ↔ as = bs :=
  List.map_inj_right fun _ _ => LftVar.ofOpt_inj.mp

@[simp] theorem LftVar.ofOpt_eq_none {a : Option Lifetime} :
    LftVar.ofOpt a = none ↔ a = none := by
  cases a with
  | none => simp
  | some α => simp

@[simp] theorem LftVar.ofOpt_eq_some_free {a : Option Lifetime} {α : Lifetime} :
    LftVar.ofOpt a = some (.free α) ↔ a = some α := by
  cases a with
  | none => simp
  | some β => simp

@[simp] theorem LftVar.ofOpt_ne_some_bound {a : Option Lifetime} {b : BoundLft} :
    LftVar.ofOpt a ≠ some (.bound b) := by
  cases a with
  | none => simp
  | some β => simp

@[simp] theorem LftVar.free_inj {α β : Lifetime} :
    LftVar.free α = LftVar.free β ↔ α = β :=
  ⟨LftVar.free.inj, congrArg _⟩

@[simp] theorem LftVar.toFree?_ofOpt (a : Option Lifetime) :
    LftVar.toFree? (LftVar.ofOpt a) = a := by
  cases a with
  | none => rfl
  | some α => rfl

@[simp] theorem LftVar.freeLifetimes_ofOpt (a : Option Lifetime) :
    LftVar.freeLifetimes (LftVar.ofOpt a) = a.toList.toFinset := by
  cases a with
  | none => rfl
  | some α => rfl

@[simp] theorem LftVar.freeLifetimes_none :
    LftVar.freeLifetimes none = ∅ := rfl

@[simp] theorem LftVar.freeLifetimes_free (α : Lifetime) :
    LftVar.freeLifetimes (some (.free α)) = {α} := rfl

@[simp] theorem LftVar.freeLifetimes_bound (b : BoundLft) :
    LftVar.freeLifetimes (some (.bound b)) = ∅ := rfl

@[simp] theorem LftVar.mem_freeLifetimes {a : Option LftVar} {α : Lifetime} :
    α ∈ LftVar.freeLifetimes a ↔ a = some (.free α) := by
  rcases a with _ | ⟨β⟩ | b
  · simp
  · simp [eq_comm]
  · simp

@[simp] theorem LftVar.map_shift_ofOpt (c : Nat) (a : Option Lifetime) :
    (LftVar.ofOpt a).map (LftVar.shift c) = LftVar.ofOpt a := by
  cases a with
  | none => rfl
  | some α => rfl

theorem LftVar.map_shift_bind (c : Nat) (a : Option Lifetime) :
    (a >>= fun α => pure (LftVar.free α)).map (LftVar.shift c) =
      (a >>= fun α => pure (LftVar.free α)) := by
  cases a with
  | none => rfl
  | some α => rfl

@[simp] theorem LftVar.map_map_ofOpt_shift (c : Nat) (αs : List (Option Lifetime)) :
    (αs.map LftVar.ofOpt).map (·.map (LftVar.shift c)) = αs.map LftVar.ofOpt := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro a _
  exact LftVar.map_shift_ofOpt c a

/-- An optional lifetime of a type is closed (not bound) exactly when it is an
    optional free lifetime. -/
theorem LftVar.closed_iff_exists_ofOpt {α : Option LftVar} :
    LftVar.Closed α ↔ ∃ a, α = LftVar.ofOpt a := by
  rcases α with _ | ⟨a⟩ | ⟨d, i⟩
  · exact ⟨fun _ => ⟨none, rfl⟩, fun _ => trivial⟩
  · exact ⟨fun _ => ⟨some a, rfl⟩, fun _ => trivial⟩
  · constructor
    · intro h
      simp [LftVar.Closed, LftVar.ClosedIn] at h
    · rintro ⟨a, ha⟩
      exact (LftVar.ofOpt_ne_some_bound ha.symm).elim

@[simp] theorem LftVar.closedIn_ofOpt (A : List Nat) (a : Option Lifetime) :
    LftVar.ClosedIn A (LftVar.ofOpt a) := by
  cases a with
  | none => trivial
  | some α => trivial

@[simp] theorem LftVar.closedIn_bind_free (A : List Nat) (a : Option Lifetime) :
    LftVar.ClosedIn A (a >>= fun α => pure (LftVar.free α)) := by
  cases a with
  | none => trivial
  | some α => trivial

@[simp] theorem LftVar.closed_ofOpt (a : Option Lifetime) : LftVar.Closed (LftVar.ofOpt a) :=
  LftVar.closed_iff_exists_ofOpt.mpr ⟨a, rfl⟩

theorem LftVar.Closed.ofOpt_toFree? {α : Option LftVar} (h : LftVar.Closed α) :
    LftVar.ofOpt (LftVar.toFree? α) = α := by
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp h
  rw [LftVar.toFree?_ofOpt]

/-- A list of closed optional lifetimes is the image of its free parts. -/
theorem LftVar.map_ofOpt_toFree?_of_closed {αs : List (Option LftVar)}
    (h : ∀ α ∈ αs, LftVar.Closed α) :
    (αs.map LftVar.toFree?).map LftVar.ofOpt = αs := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id αs]
  apply List.map_congr_left
  intro α hα
  exact (h α hα).ofOpt_toFree?

theorem LftVar.closed_of_mem_map_ofOpt {αs : List (Option Lifetime)} {α : Option LftVar}
    (h : α ∈ αs.map LftVar.ofOpt) : LftVar.Closed α := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
  exact LftVar.closed_ofOpt a

/-- Validity of an optional lifetime variable, as seen by `Γ ⊢ valid(τ)`
    (`Value.AllValidLifetimes`): a bound lifetime is ignored, an optional free
    lifetime must be valid. -/
def LftLiveOptV (Γ : LftCtx) (α : Option LftVar) : Prop :=
  match α with
  | some (.bound _) => True
  | α => LftLiveOpt Γ (LftVar.toFree? α)

/-- Liveness of an optional lifetime variable, as seen by `Γ ⊢ live(τ)`
    (`Value.AllLiveLifetimes`): a bound lifetime is ignored, an optional free
    lifetime must be live. -/
def LftLiveNonemptyV (Γ : LftCtx) (α : Option LftVar) : Prop :=
  match α with
  | some (.bound _) => True
  | α => LftLiveNonempty Γ (LftVar.toFree? α)

@[simp] theorem LftLiveOptV_ofOpt {Γ : LftCtx} {a : Option Lifetime} :
    LftLiveOptV Γ (LftVar.ofOpt a) ↔ LftLiveOpt Γ a := by
  cases a with
  | none => rfl
  | some α => rfl

@[simp] theorem LftLiveNonemptyV_ofOpt {Γ : LftCtx} {a : Option Lifetime} :
    LftLiveNonemptyV Γ (LftVar.ofOpt a) ↔ LftLiveNonempty Γ a := by
  cases a with
  | none => rfl
  | some α => rfl

@[simp] theorem LftLiveOptV_none {Γ : LftCtx} : LftLiveOptV Γ none :=
  Or.inl rfl

@[simp] theorem LftLiveOptV_free {Γ : LftCtx} {α : Lifetime} :
    LftLiveOptV Γ (some (.free α)) ↔ LftLive Γ α :=
  (LftLiveOptV_ofOpt (a := some α)).trans (by simp [LftLiveOpt, LftLiveNonempty, LftLive])

@[simp] theorem LftLiveOptV_bound {Γ : LftCtx} {b : BoundLft} :
    LftLiveOptV Γ (some (.bound b)) := trivial

@[simp] theorem LftLiveNonemptyV_none {Γ : LftCtx} : ¬ LftLiveNonemptyV Γ none :=
  id

@[simp] theorem LftLiveNonemptyV_free {Γ : LftCtx} {α : Lifetime} :
    LftLiveNonemptyV Γ (some (.free α)) ↔ LftLive Γ α :=
  LftLiveNonemptyV_ofOpt (a := some α)

@[simp] theorem LftLiveNonemptyV_bound {Γ : LftCtx} {b : BoundLft} :
    LftLiveNonemptyV Γ (some (.bound b)) := trivial

theorem LftLiveOptV.toFree? {Γ : LftCtx} {α : Option LftVar} (h : LftLiveOptV Γ α) :
    LftLiveOpt Γ (LftVar.toFree? α) := by
  match α, h with
  | some (.bound _), _ => exact Or.inl rfl
  | none, h => exact h
  | some (.free _), h => exact h

theorem LftLiveNonemptyV.toFree? {Γ : LftCtx} {α : Option LftVar}
    (h : LftLiveNonemptyV Γ α) (hcl : LftVar.Closed α) :
    LftLiveNonempty Γ (LftVar.toFree? α) := by
  match α, h, hcl with
  | some (.bound ⟨_, _⟩), _, hcl => exact absurd hcl (by simp [LftVar.Closed, LftVar.ClosedIn])
  | none, h, _ => exact h
  | some (.free _), h, _ => exact h

theorem LftLiveNonemptyV.toLftLiveOptV {Γ : LftCtx} {α : Option LftVar}
    (h : LftLiveNonemptyV Γ α) : LftLiveOptV Γ α := by
  match α, h with
  | some (.bound _), _ => trivial
  | none, h => exact h.elim
  | some (.free _), h => exact Or.inr h

/-- Validity of an optional lifetime of a type, as seen by the inductive
    judgements whose lifetime metavariables are optional free lifetimes (e.g.
    `Value.noLifetimeFor`): it is an optional *free* lifetime (`LftVar.ofOpt`)
    which is valid (a bound lifetime is not valid). -/
def LftLiveOptF (Γ : LftCtx) (α : Option LftVar) : Prop :=
  ∃ a, α = LftVar.ofOpt a ∧ LftLiveOpt Γ a

@[simp] theorem LftLiveOptF_ofOpt {Γ : LftCtx} {a : Option Lifetime} :
    LftLiveOptF Γ (LftVar.ofOpt a) ↔ LftLiveOpt Γ a := by
  constructor
  · rintro ⟨b, hb, h⟩
    rw [LftVar.ofOpt_inj] at hb
    exact hb ▸ h
  · intro h
    exact ⟨a, rfl, h⟩

@[simp] theorem LftLiveOptF_bound {Γ : LftCtx} {b : BoundLft} :
    ¬ LftLiveOptF Γ (some (.bound b)) := by
  rintro ⟨a, ha, -⟩
  exact LftVar.ofOpt_ne_some_bound ha.symm

theorem LftLiveOptF.closed {Γ : LftCtx} {α : Option LftVar} (h : LftLiveOptF Γ α) :
    LftVar.Closed α := by
  obtain ⟨a, rfl, -⟩ := h
  exact LftVar.closed_ofOpt a

theorem LftLiveOptF.toV {Γ : LftCtx} {α : Option LftVar} (h : LftLiveOptF Γ α) :
    LftLiveOptV Γ α := by
  obtain ⟨a, rfl, h⟩ := h
  exact LftLiveOptV_ofOpt.mpr h

theorem LftLiveOptV.toF {Γ : LftCtx} {α : Option LftVar} (h : LftLiveOptV Γ α)
    (hcl : LftVar.Closed α) : LftLiveOptF Γ α := by
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hcl
  exact LftLiveOptF_ofOpt.mpr (LftLiveOptV_ofOpt.mp h)

/-- Opening a binder does not change an optional free lifetime. -/
@[simp] theorem LftVar.bind_openLft_ofOpt (k : Nat) (βs : List (Option Lifetime))
    (a : Option Lifetime) : (LftVar.ofOpt a).bind (LftVar.openLft k βs) = LftVar.ofOpt a := by
  cases a with
  | none => rfl
  | some α => rfl

/-- `LftVar.bind_openLft_ofOpt` for the coercion of a rule metavariable. -/
@[simp] theorem LftVar.bind_openLft_monadLift (k : Nat) (βs : List (Option Lifetime))
    (a : Option Lifetime) :
    (a >>= fun α => pure (LftVar.free α)).bind (LftVar.openLft k βs) =
      (a >>= fun α => pure (LftVar.free α)) := by
  cases a with
  | none => rfl
  | some α => rfl

/-- `LftVar.bind_openLft_ofOpt` on a list. -/
@[simp] theorem LftVar.map_bind_openLft_map_ofOpt (k : Nat) (βs : List (Option Lifetime))
    (αs : List (Option Lifetime)) :
    (αs.map LftVar.ofOpt).map (·.bind (LftVar.openLft k βs)) = αs.map LftVar.ofOpt := by
  simp only [List.map_map, Function.comp_def, LftVar.bind_openLft_ofOpt]


/-- A closed optional lifetime is the coercion of a rule metavariable. -/
theorem LftVar.exists_monadLift_of_closed {α : Option LftVar} (h : LftVar.Closed α) :
    ∃ a : Option Lifetime, α = (a >>= fun x => pure (LftVar.free x)) := by
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp h
  exact ⟨a, (LftVar.monadLift_eq_ofOpt a).symm⟩

/-- A list of closed optional lifetimes is the coercion of a list of optional
    free lifetimes. -/
theorem LftVar.exists_map_ofOpt_of_closed {αs : List (Option LftVar)}
    (h : ∀ α ∈ αs, LftVar.Closed α) : ∃ αs' : List (Option Lifetime), αs = αs'.map LftVar.ofOpt :=
  ⟨αs.map LftVar.toFree?, (LftVar.map_ofOpt_toFree?_of_closed h).symm⟩

end BorrowCheck.BC

end
