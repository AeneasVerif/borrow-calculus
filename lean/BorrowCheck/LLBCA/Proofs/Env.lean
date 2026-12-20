module

public import BorrowCheck.LLBCA.Env

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Structural equations for the environment element list

`Env.bindings` is the frame-free *view* of `Env.elems` that every predicate
quantifying over the whole environment uses; these are the equations that let
`simp` see through it. See `doc/Proofs/llbca.typ` (§ Environments). -/

@[simp] theorem Env.bindings_nil (U : Finset BC.LftConstraint) : (Env.mk [] U).bindings = [] := rfl

@[simp] theorem Env.bindings_cons_binding (b : Binder) (v : Value)
    (rest : List EnvElem) (U : Finset BC.LftConstraint) :
    (Env.mk (.binding b v :: rest) U).bindings = (b, v) :: (Env.mk rest U).bindings := rfl

@[simp] theorem Env.bindings_cons_frame (rest : List EnvElem) (U : Finset BC.LftConstraint) :
    (Env.mk (.frame :: rest) U).bindings = (Env.mk rest U).bindings := rfl

@[simp] theorem Env.lookup_cons_succ (b : Binder) (v : Value)
    (rest : List EnvElem) (U : Finset BC.LftConstraint) (i : Nat) :
    (Env.mk (.binding b v :: rest) U).lookup (i + 1) = (Env.mk rest U).lookup i := rfl

@[simp] theorem Env.lookup_cons_frame (rest : List EnvElem) (U : Finset BC.LftConstraint) (i : Nat) :
    (Env.mk (.frame :: rest) U).lookup i = (Env.mk rest U).lookup i := rfl

@[simp] theorem Env.bindings_consAnon (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).bindings =
      (.anon, v) :: Ω.bindings := rfl

@[simp] theorem Env.bindings_pushAnon (Ω : Env) (v : Value) :
    (Env.pushAnon Ω v).bindings = (.anon, v) :: Ω.bindings := rfl

@[simp] theorem Env.bindings_pushFrame (Ω : Env) :
    (Env.pushFrame Ω).bindings = Ω.bindings := rfl

@[simp] theorem Env.curFrame_consAnon (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).curFrame = Env.consAnon v Ω.curFrame := rfl

@[simp] theorem Env.curFrame_pushAnon (Ω : Env) (v : Value) :
    (Env.pushAnon Ω v).curFrame = Env.pushAnon Ω.curFrame v := rfl

@[simp] theorem Env.curFrame_cons_binding (b : Binder) (v : Value)
    (rest : List EnvElem) (U : Finset BC.LftConstraint) :
    (Env.mk (.binding b v :: rest) U).curFrame =
      Env.mk (.binding b v :: (Env.mk rest U).curFrame.elems) ∅ := rfl

@[simp] theorem Env.curFrame_cons_frame (rest : List EnvElem) (U : Finset BC.LftConstraint) :
    (Env.mk (.frame :: rest) U).curFrame = Env.mk [] ∅ := rfl

@[simp] theorem Env.bindings_consAnonList (vs : List Value) (Ω : Env) :
    (Env.consAnonList vs Ω).bindings =
      vs.map (fun v => (.anon, v)) ++ Ω.bindings := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      show (Env.consAnon v (Env.consAnonList vs Ω)).bindings = _
      rw [Env.bindings_consAnon, ih]
      simp

/-- Updating the same binding position twice keeps only the second value. -/
theorem Env.updateElems_override : ∀ (el : List EnvElem) (i : Nat) (a b : Value),
    Env.updateElems (Env.updateElems el i a) i b = Env.updateElems el i b
  | [], _, _, _ => rfl
  | .frame :: t, i, a, b => by
      simp [Env.updateElems, Env.updateElems_override t i a b]
  | .binding _ _ :: _, 0, _, _ => by simp [Env.updateElems]
  | .binding _ _ :: t, i + 1, a, b => by
      simp [Env.updateElems, Env.updateElems_override t i a b]

/-- An out-of-range binding position leaves the environment alone. -/
theorem Env.bindings_update_of_none : ∀ (Ω : Env) (i : Nat) (v : Value),
    Ω.bindings[i]? = none → (Ω.update i v).bindings = Ω.bindings := by
  intro Ω
  cases Ω with
  | mk elems U =>
      induction elems with
      | nil => intro i v _; rfl
      | cons e rest ih =>
          intro i v h
          cases e with
          | frame =>
              simpa [Env.update, Env.updateElems] using ih i v (by simpa using h)
          | binding b w =>
              cases i with
              | zero => simp at h
              | succ i =>
                  simp only [Env.bindings_cons_binding,
                    List.getElem?_cons_succ] at h
                  simpa [Env.update, Env.updateElems] using ih i v h

/-- `Env.update` acts on `Env.bindings` exactly as `List.set` does. -/
theorem Env.bindings_update (Ω : Env) (i : Nat) (v : Value) {b : Binder}
    {w : Value} (h : Ω.bindings[i]? = some (b, w)) :
    (Ω.update i v).bindings = Ω.bindings.set i (b, v) := by
  unfold Env.update
  cases Ω with
  | mk elems U =>
      induction elems generalizing i with
      | nil => simp [Env.bindings] at h
      | cons e rest ih =>
          cases e with
          | frame =>
              simpa [Env.updateElems] using ih i (by simpa using h)
          | binding b₀ w₀ =>
              cases i with
              | zero =>
                  simp only [Env.bindings_cons_binding, List.getElem?_cons_zero,
                    Option.some.injEq] at h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
                  simp [Env.updateElems]
              | succ i =>
                  simp only [Env.bindings_cons_binding,
                    List.getElem?_cons_succ] at h
                  simpa [Env.updateElems] using ih i h

/-- The bindings of the current frame are a prefix of the environment's bindings:
    `Env.curFrame` keeps a prefix of `Env.elems`. This is what makes a position
    produced by `Env.findVarPos` — which searches the current frame only — a valid
    position in the whole environment. -/
theorem Env.curFrame_bindings_prefix (Ω : Env) :
    Ω.curFrame.bindings <+: Ω.bindings := by
  unfold Env.curFrame Env.bindings
  exact (List.takeWhile_prefix _).filterMap _

/-- Below the length of the current frame, both binding views agree. -/
theorem Env.curFrame_bindings_getElem? {Ω : Env} {i : Nat}
    (h : i < Ω.curFrame.bindings.length) :
    Ω.curFrame.bindings[i]? = Ω.bindings[i]? := by
  obtain ⟨t, ht⟩ := Ω.curFrame_bindings_prefix
  rw [← ht, List.getElem?_append_left h]

/-- A position that looks up successfully names a binding of the environment. -/
theorem Env.mem_bindings_of_lookup {Ω : Env} {i : Nat} {v : Value}
    (h : Ω.lookup i = some v) : ∃ b, (b, v) ∈ Ω.bindings := by
  unfold Env.lookup at h
  obtain ⟨p, hp, hv⟩ := Option.map_eq_some_iff.mp h
  subst hv
  exact ⟨p.1, by simpa using List.mem_of_getElem? hp⟩

/-- A binding of the current frame is a binding of the whole environment. -/
theorem Env.mem_bindings_of_mem_curFrame {Ω : Env} {p : Binder × Value}
    (h : p ∈ Ω.curFrame.bindings) : p ∈ Ω.bindings :=
  Ω.curFrame_bindings_prefix.subset h

/-- A position beyond the current frame leaves the current frame alone. -/
theorem Env.curFrame_bindings_update_of_none :
    ∀ (Ω : Env) (i : Nat) (v : Value),
      Ω.curFrame.bindings[i]? = none →
      (Ω.update i v).curFrame.bindings = Ω.curFrame.bindings := by
  intro Ω
  cases Ω with
  | mk elems U =>
      induction elems with
      | nil => intro i v _; rfl
      | cons e rest ih =>
          intro i v h
          cases e with
          | frame => rfl
          | binding b w =>
              cases i with
              | zero => simp at h
              | succ i =>
                  simp only [Env.curFrame_cons_binding,
                    Env.bindings_cons_binding,
                    List.getElem?_cons_succ] at h
                  simpa [Env.update, Env.updateElems, Env.curFrame]
                    using ih i v h

theorem Env.lookup_of_curFrame {Ω : Env} {i : Nat} {v : Value}
    (h : Ω.curFrame.lookup i = some v) : Ω.lookup i = some v := by
  unfold Env.lookup at h ⊢
  obtain ⟨p, hp, hv⟩ := Option.map_eq_some_iff.mp h
  rw [← Env.curFrame_bindings_getElem? (List.getElem?_eq_some_iff.mp hp).1, hp]
  simpa using hv

/-- `Env.update` acts on the bindings of the *current frame* as `List.set` does,
    provided the position lies inside that frame. -/
theorem Env.curFrame_bindings_update (Ω : Env) (i : Nat) (v : Value)
    {b : Binder} {w : Value} (h : Ω.curFrame.bindings[i]? = some (b, w)) :
    (Ω.update i v).curFrame.bindings = Ω.curFrame.bindings.set i (b, v) := by
  unfold Env.update
  cases Ω with
  | mk elems U =>
      induction elems generalizing i with
      | nil => simp [Env.curFrame, Env.bindings] at h
      | cons e rest ih =>
          cases e with
          | frame => simp [Env.curFrame, Env.bindings] at h
          | binding b₀ w₀ =>
              cases i with
              | zero =>
                  simp only [Env.curFrame_cons_binding,
                    Env.bindings_cons_binding, List.getElem?_cons_zero,
                    Option.some.injEq] at h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
                  simp [Env.updateElems, Env.curFrame]
              | succ i =>
                  simp only [Env.curFrame_cons_binding,
                    Env.bindings_cons_binding, List.getElem?_cons_succ] at h
                  simpa [Env.updateElems, Env.curFrame] using ih i h

/-- **An update never moves the frame boundary.** Whether the position falls
    inside the current frame or beyond it, `Env.update` replaces one binding in
    place, so the number of bindings of the current frame — the yardstick that
    separates the current frame from the outer ones — is unchanged. -/
theorem Env.curFrame_bindings_length_update (Ω : Env) (i : Nat) (v : Value) :
    (Ω.update i v).curFrame.bindings.length = Ω.curFrame.bindings.length := by
  cases hget : Ω.curFrame.bindings[i]? with
  | none => rw [Env.curFrame_bindings_update_of_none Ω i v hget]
  | some p =>
      obtain ⟨b, w⟩ := p
      rw [Env.curFrame_bindings_update Ω i v hget, List.length_set]

/-- A binding position produced by `Env.findVarPos` lies inside the current
    frame, which is where the search ran. -/
theorem Env.lt_curFrame_length_of_findVarPos {Ω : Env} {x : String} {i : Nat}
    (hfind : Ω.findVarPos x = some i) :
    i < Ω.curFrame.bindings.length := by
  rw [Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hfind
  obtain ⟨hlt, _⟩ := hfind
  exact hlt

theorem Env.curFrame_bindings_getElem?_of_findVarPos {Ω : Env} {x : String}
    {i : Nat} (hfind : Ω.findVarPos x = some i) :
    Ω.curFrame.bindings[i]? = Ω.bindings[i]? :=
  Env.curFrame_bindings_getElem? (Env.lt_curFrame_length_of_findVarPos hfind)

/-- A binding position produced by `Env.findVarPos` names the variable it was
    resolved from. The search runs in the current frame only, so a whole-environment
    `getElem?` at that position has to be brought back to the frame first. -/
theorem Env.binder_of_findVarPos {Ω : Env} {x : String} {i : Nat}
    {b : Binder} {v : Value}
    (hfind : Ω.findVarPos x = some i)
    (hget : Ω.bindings[i]? = some (b, v)) :
    b = .named x := by
  have hget_c : Ω.curFrame.bindings[i]? = some (b, v) := by
    rw [Env.curFrame_bindings_getElem?_of_findVarPos hfind]
    exact hget
  have hlt := Env.lt_curFrame_length_of_findVarPos hfind
  rw [Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hfind
  obtain ⟨_, hnamed, _⟩ := hfind
  have hentry :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget_c)
  rw [hentry] at hnamed
  simpa using hnamed

/-! ### Splitting an environment at its first frame

`Env.curFrame` keeps the elements *before* the first `Frame`; `Env.afterCurFrame`
keeps the elements *from* that `Frame` on, the `Frame` included. The two together
rebuild `Ω.elems`, which is what lets a statement about the whole environment be
split into one about the current frame — the part BC sees — and one about the
outer frames, which BC does not see and which must therefore be carried through
unchanged. -/

/-- `Ω`'s elements from its first `Frame` on, that `Frame` included.

    Unlike `Env.outFrames` it *keeps* the delimiting `Frame`, so that it is the
    exact complement of `Env.curFrame` (`Env.elems_curFrame_append`). -/
def Env.afterCurFrame (Ω : Env) : Env :=
  ⟨Ω.elems.dropWhile (fun e => match e with | .frame => false | _ => true), ∅⟩

theorem Env.elems_curFrame_append (Ω : Env) :
    Ω.curFrame.elems ++ Ω.afterCurFrame.elems = Ω.elems :=
  List.takeWhile_append_dropWhile

/-- The current frame has no frame of its own: `Env.afterCurFrame` starts at one. -/
theorem Env.curFrame_afterCurFrame (Ω : Env) :
    Ω.afterCurFrame.curFrame = Env.mk [] ∅ := by
  cases Ω with
  | mk elems _ =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

/-- `Env.afterCurFrame` is idempotent: it either is empty or starts at a `Frame`,
    and in both cases dropping the leading non-`Frame` elements changes nothing. -/
theorem Env.afterCurFrame_afterCurFrame (Ω : Env) :
    Ω.afterCurFrame.afterCurFrame = Ω.afterCurFrame := by
  cases Ω with
  | mk elems _ =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

/-- `Env.outFrames` and `Env.afterCurFrame` differ only by the delimiting
    `Frame`, which carries no value, so they have the same bindings. -/
theorem Env.outFrames_bindings (Ω : Env) :
    Ω.outFrames.bindings = Ω.afterCurFrame.bindings := by
  cases Ω with
  | mk elems _ =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

/-- Every binding is either in the current frame or in an outer one. -/
theorem Env.bindings_eq_curFrame_append (Ω : Env) :
    Ω.bindings = Ω.curFrame.bindings ++ Ω.afterCurFrame.bindings := by
  cases Ω with
  | mk elems U =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              show (b, v) :: (Env.mk rest U).bindings =
                ((b, v) :: (Env.mk rest U).curFrame.bindings) ++
                  (Env.mk rest U).afterCurFrame.bindings
              rw [ih]
              rfl

/-- Prepending a binding leaves the outer frames alone: the new element sits in
    the current frame. -/
@[simp] theorem Env.outFrames_bindings_consAnon (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).outFrames.bindings = Ω.outFrames.bindings := rfl

@[simp] theorem Env.outFrames_bindings_pushAnon (Ω : Env)
    (v : Value) :
    (Env.pushAnon Ω v).outFrames.bindings = Ω.outFrames.bindings := rfl

/-- Replace the *current frame* of `Ω` by the bindings `bl`, leaving every outer
    frame and `Ω.upConstraints` exactly where they are. -/
def Env.withCurFrame (Ω : Env) (bl : List (Binder × Value)) : Env :=
  ⟨bl.map (fun p => EnvElem.binding p.1 p.2) ++ Ω.afterCurFrame.elems, Ω.upConstraints⟩

@[simp] theorem Env.bindings_withCurFrame (Ω : Env)
    (bl : List (Binder × Value)) :
    (Ω.withCurFrame bl).bindings = bl ++ Ω.afterCurFrame.bindings := by
  show (List.filterMap _ (bl.map (fun p => EnvElem.binding p.1 p.2) ++
    Ω.afterCurFrame.elems)) = _
  rw [List.filterMap_append]
  congr 1
  induction bl with
  | nil => rfl
  | cons p rest ih =>
      show (p.1, p.2) :: List.filterMap _ (rest.map _) = p :: rest
      rw [ih]

@[simp] theorem Env.curFrame_bindings_withCurFrame (Ω : Env)
    (bl : List (Binder × Value)) :
    (Ω.withCurFrame bl).curFrame.bindings = bl := by
  induction bl with
  | nil =>
      show Ω.afterCurFrame.curFrame.bindings = []
      rw [Env.curFrame_afterCurFrame]
      rfl
  | cons p rest ih =>
      show (p.1, p.2) :: (Ω.withCurFrame rest).curFrame.bindings = p :: rest
      rw [ih]

/-- Replacing the current frame leaves the outer frames exactly where they are:
    `Env.withCurFrame` keeps `Ω.afterCurFrame.elems` verbatim, and the new
    current frame contributes no `Frame` of its own. -/
theorem Env.afterCurFrame_withCurFrame (Ω : Env)
    (bl : List (Binder × Value)) :
    (Ω.withCurFrame bl).afterCurFrame = Ω.afterCurFrame := by
  induction bl with
  | nil =>
      show Ω.afterCurFrame.afterCurFrame = Ω.afterCurFrame
      exact Ω.afterCurFrame_afterCurFrame
  | cons p rest ih => exact ih

/-- The outer-frame bindings are invariant under a replacement of the current
    frame. This is what transports the *outer frames are frozen* invariant
    (`doc/Proofs/llbca.typ`, § Environments) across `Reorg-Subtype`, whose
    retargeting rewrites the current frame only. -/
@[simp] theorem Env.outFrames_bindings_withCurFrame (Ω : Env)
    (bl : List (Binder × Value)) :
    (Ω.withCurFrame bl).outFrames.bindings = Ω.outFrames.bindings := by
  rw [Env.outFrames_bindings, Env.outFrames_bindings,
    Env.afterCurFrame_withCurFrame]

/-- Updating a binding of the *current frame* leaves the outer frames alone.
    `Env.updateElems` walks the element list, so an index below the number of
    current-frame bindings is consumed before the first `Frame` is reached. -/
theorem Env.afterCurFrame_update_of_lt :
    ∀ (Ω : Env) (i : Nat) (v : Value),
      i < Ω.curFrame.bindings.length →
      (Ω.update i v).afterCurFrame = Ω.afterCurFrame
  | ⟨[], _⟩, _, _, h => by simp [Env.curFrame, Env.bindings] at h
  | ⟨.frame :: _, _⟩, _, _, h => by simp [Env.curFrame, Env.bindings] at h
  | ⟨.binding b w :: rest, _⟩, 0, v, _ => rfl
  | ⟨.binding b w :: rest, U⟩, i + 1, v, h => by
      have hrest : i < (Env.mk rest U).curFrame.bindings.length := by
        simpa [Env.curFrame, Env.bindings] using h
      exact Env.afterCurFrame_update_of_lt ⟨rest, U⟩ i v hrest

/-- The outer-frame bindings are invariant under an update of a current-frame
    binding. -/
theorem Env.outFrames_bindings_update_of_lt (Ω : Env) (i : Nat) (v : Value)
    (h : i < Ω.curFrame.bindings.length) :
    (Ω.update i v).outFrames.bindings = Ω.outFrames.bindings := by
  rw [Env.outFrames_bindings, Env.outFrames_bindings,
    Env.afterCurFrame_update_of_lt Ω i v h]

/-- A binding of the updated environment is either a binding of the original, or
    the freshly written value sitting at the updated position. -/
theorem Env.mem_bindings_update :
    ∀ (Ω : Env) (i : Nat) (v : Value) (p : Binder × Value),
      p ∈ (Ω.update i v).bindings →
      p ∈ Ω.bindings ∨
        (p.2 = v ∧ ∃ w, (p.1, w) ∈ Ω.bindings ∧ Ω.lookup i = some w)
  | ⟨[], _⟩, _, _, _, hp => by simp [Env.update, Env.updateElems, Env.bindings] at hp
  | ⟨.frame :: rest, U⟩, i, v, p, hp =>
      Env.mem_bindings_update ⟨rest, U⟩ i v p hp
  | ⟨.binding b w :: rest, _⟩, 0, v, p, hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inr ⟨rfl, w, List.mem_cons_self .., rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ hp)
  | ⟨.binding b w :: rest, U⟩, i + 1, v, p, hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inl (List.mem_cons_self ..)
      · rcases Env.mem_bindings_update ⟨rest, U⟩ i v p hp with hp | ⟨hv, w', hmem, hlook⟩
        · exact Or.inl (List.mem_cons_of_mem _ hp)
        · exact Or.inr ⟨hv, w', List.mem_cons_of_mem _ hmem, hlook⟩

/-- The outer-frame counterpart of `Env.mem_bindings_update`. -/
theorem Env.mem_outFrames_bindings_update :
    ∀ (Ω : Env) (i : Nat) (v : Value) (p : Binder × Value),
      p ∈ (Ω.update i v).outFrames.bindings →
      p ∈ Ω.outFrames.bindings ∨
        (p.2 = v ∧ ∃ w, (p.1, w) ∈ Ω.outFrames.bindings ∧ Ω.lookup i = some w)
  | ⟨[], _⟩, _, _, _, hp => by
      simp [Env.update, Env.updateElems, Env.outFrames, Env.bindings] at hp
  | ⟨.frame :: rest, U⟩, i, v, p, hp =>
      Env.mem_bindings_update ⟨rest, U⟩ i v p hp
  | ⟨.binding b w :: rest, _⟩, 0, v, p, hp => Or.inl hp
  | ⟨.binding b w :: rest, U⟩, i + 1, v, p, hp =>
      Env.mem_outFrames_bindings_update ⟨rest, U⟩ i v p hp

@[simp] theorem Value.loanSet_tuple (vs : List Value) :
    (Value.tuple vs).loanSet =
      (Values.loans vs).toFinset := by
  simp only [Value.loanSet, Value.loans]

theorem Values.loans_of_mem {v : Value} {vs : List Value}
    (hv : v ∈ vs) {ℓ : LoanId} (hℓ : ℓ ∈ v.loans) :
    ℓ ∈ Values.loans vs := by
  induction vs with
  | nil => simp at hv
  | cons head tail ih =>
      simp only [List.mem_cons] at hv
      simp only [Values.loans, List.mem_append]
      cases hv with
      | inl heq =>
          subst heq
          exact Or.inl hℓ
      | inr htail =>
          exact Or.inr (ih htail)

theorem Values.loans_of_getElem?_eq_some {vs : List Value} {i : Nat}
    {v : Value} (hget : vs[i]? = some v) {ℓ : LoanId}
    (hℓ : ℓ ∈ v.loans) :
    ℓ ∈ Values.loans vs := by
  obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hget
  apply Values.loans_of_mem (v := v) (vs := vs)
  · rw [← heq]
    exact List.getElem_mem hi
  · exact hℓ

@[simp] theorem Value.loanSet_mutBorrow (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ₀ τ : BC.Ty) (v : Value) :
    (Value.mutBorrow ℓ α₀ α τ₀ τ v).loanSet = insert ℓ v.loanSet := by
  ext k
  simp [Value.loanSet, Value.loans]

@[simp] theorem Value.loanSet_shrLoan (vis : Bool) (ℓ : LoanId) (α : Option Lifetime)
    (v : Value) :
    (Value.shrLoan vis ℓ α v).loanSet = insert ℓ v.loanSet := by
  ext k
  simp [Value.loanSet, Value.loans]

@[simp] theorem Value.loanSet_virtualMutLoan (α₀ α : Lifetime) (v : Value)
    (τ_f : BC.Ty) (τs : List BC.Ty) :
    (Value.virtualMutLoan α₀ α v τ_f τs).loanSet = v.loanSet := by
  simp only [Value.loanSet, Value.loans]

@[simp] theorem Value.loanSet_fakeMutLoan (α : Option Lifetime) (v : Value) :
    (Value.fakeMutLoan α v).loanSet = v.loanSet := by
  simp only [Value.loanSet, Value.loans]

@[simp] theorem Value.loanSet_box (v : Value) :
    (Value.box v).loanSet = v.loanSet := by
  simp only [Value.loanSet, Value.loans]

@[simp] theorem Value.loanSet_bot_some (v : Value) (τ : BC.Ty) :
    (Value.bot (some v) τ).loanSet = v.loanSet := by
  simp only [Value.loanSet, Value.loans]


@[simp] theorem latestFuture_append (τ_f : BC.Ty)
    (τs τs' : List BC.Ty) :
    latestFuture τ_f (τs ++ τs') =
      latestFuture (latestFuture τ_f τs) τs' := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih => exact ih τ

@[simp] theorem Env.consAnonList_nil (env : Env) : Env.consAnonList [] env = env := rfl

@[simp] theorem Env.consAnonList_cons (v : Value) (vs : List Value) (env : Env) :
    Env.consAnonList (v :: vs) env = Env.consAnon v (Env.consAnonList vs env) := rfl

@[simp] theorem Env.elems_withUp (Ω : Env) (U : Finset BC.LftConstraint) :
    (Ω.withUp U).elems = Ω.elems := rfl

@[simp] theorem Env.upConstraints_withUp (Ω : Env) (U : Finset BC.LftConstraint) :
    (Ω.withUp U).upConstraints = U := rfl

@[simp] theorem Env.bindings_withUp (Ω : Env) (U : Finset BC.LftConstraint) :
    (Ω.withUp U).bindings = Ω.bindings := rfl

@[simp] theorem Env.curFrame_withUp (Ω : Env) (U : Finset BC.LftConstraint) :
    (Ω.withUp U).curFrame = Ω.curFrame := rfl

@[simp] theorem Env.outFrames_withUp (Ω : Env) (U : Finset BC.LftConstraint) :
    (Ω.withUp U).outFrames = Ω.outFrames := rfl

@[simp] theorem Env.afterCurFrame_withUp (Ω : Env) (U : Finset BC.LftConstraint) :
    (Ω.withUp U).afterCurFrame = Ω.afterCurFrame := rfl

@[simp] theorem Env.hidden_withUp (Ω : Env) (U : Finset BC.LftConstraint) :
    (Ω.withUp U).hidden = Ω.hidden := rfl

@[simp] theorem Env.upConstraints_consAnon (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).upConstraints = Ω.upConstraints := rfl

@[simp] theorem Env.upConstraints_consAnonList (vs : List Value) (Ω : Env) :
    (Env.consAnonList vs Ω).upConstraints = Ω.upConstraints := by
  induction vs with
  | nil => rfl
  | cons v vs ih => exact ih

@[simp] theorem Env.upConstraints_update (Ω : Env) (i : Nat) (v : Value) :
    (Ω.update i v).upConstraints = Ω.upConstraints := rfl

@[simp] theorem Env.upConstraints_pushAnon (Ω : Env) (v : Value) :
    (Ω.pushAnon v).upConstraints = Ω.upConstraints := rfl

@[simp] theorem Env.upConstraints_pushFrame (Ω : Env) :
    Ω.pushFrame.upConstraints = Ω.upConstraints := rfl

@[simp] theorem Env.upConstraints_popFrame (Ω : Env) :
    Ω.popFrame.upConstraints = Ω.upConstraints := rfl

@[simp] theorem Env.upConstraints_withCurFrame (Ω : Env) (bl : List (Binder × Value)) :
    (Ω.withCurFrame bl).upConstraints = Ω.upConstraints := rfl

end BorrowCheck.LLBCA

end
