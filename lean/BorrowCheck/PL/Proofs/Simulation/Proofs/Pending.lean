module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Free
public import BorrowCheck.PL.Proofs.Simulation.Proofs.PlaceLoc

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Normalised related states and pending roots

Pending rvalue results are represented by *virtual* named roots: an LLBC
binding `named tmp` with a fresh PL block. Every intermediate state of an
rvalue evaluation is then an ordinary related state. This file provides the
normalised form `NInv` of a related state and the step that pushes a root
holding a *plain* value (literals, bottoms and shared borrows under tuples and
ADTs). -/

variable {D : BC.DeclCtx} {H : Heap} {Ω : LLBC.Env} {σ : IdSubst}

/-- A related state whose identifier substitution is normalised: loans at
    locations have σ entries, and every location, box target and binding block
    is allocated. -/
structure NInv (D : BC.DeclCtx) (H : Heap) (Ω_l : Env) (Ω : LLBC.Env) (σ : IdSubst) :
    Prop where
  env : EnvInv D Ω
  sep : Separated Ω_l Ω σ
  rel : ∀ n, EnvRel D H Ω σ n Ω_l Ω
  σl : ∀ m q X ℓ, Loc Ω_l Ω σ m q → LLBC.EnvRead Ω m X → loan X = some ℓ →
    ∃ p, σ.loan ℓ = some p
  dom : ∀ m q, Loc Ω_l Ω σ m q → q.id_block ∈ H.dom
  boxDom : ∀ b i, σ.box b = some i → i ∈ H.dom
  bind : ∀ x i, EnvElem.binding x i ∈ Ω_l → i ∈ H.dom
  used : ∀ ℓ p, σ.loan ℓ = some p → Used Ω ℓ
  usedBox : ∀ b i, σ.box b = some i → UsedBox Ω b

theorem _root_.BorrowCheck.PL.HeapRead.mem_dom {π : Path} {v : Value} (h : HeapRead H π v) :
    π.id_block ∈ H.dom := by
  cases h with
  | base hπ hl _ =>
      subst hπ
      exact Heap.mem_dom_of_lookup hl

theorem _root_.BorrowCheck.PL.HeapRead.update_fresh {π : Path} {v : Value} {φ : BlockId}
    {blk : Block} (hφ : φ ∉ H.dom) (h : HeapRead H π v) : HeapRead (H.update φ blk) π v :=
  (HeapRead.update_ne (fun he => hφ (by rw [← he]; exact h.mem_dom))).mpr h

section Norm

variable {Ω_l : Env}

/-- The PL location of a reached location holds a value. -/
theorem Reach.heapRead (henv : EnvInv D Ω) (hsep : Separated Ω_l Ω σ)
    (hrel : ∀ n, EnvRel D H Ω σ n Ω_l Ω) {ρ : LLBC.Path} {q : Path} (h : Reach Ω ρ)
    (hl : Loc Ω_l Ω σ ρ q) : q.id_block ∈ H.dom := by
  obtain ⟨_, _, _, hh, _⟩ := Reach.localOK henv hsep hrel h hl
  exact hh.mem_dom

/-- Normalising σ yields a normalised related state. -/
theorem NInv.of {σ₀ : IdSubst} (henv : EnvInv D Ω) (hsep₀ : Separated Ω_l Ω σ₀)
    (hrel₀ : ∀ n, EnvRel D H Ω σ₀ n Ω_l Ω)
    (hbind : ∀ x i, EnvElem.binding x i ∈ Ω_l → i ∈ H.dom) :
    NInv D H Ω_l Ω (normσ Ω σ₀) := by
  have hsep := hsep₀.normσ
  have hrel : ∀ n, EnvRel D H Ω (normσ Ω σ₀) n Ω_l Ω := fun n => (hrel₀ n).normσ [] rfl
  have hσl : ∀ m q X ℓ, Loc Ω_l Ω (normσ Ω σ₀) m q → LLBC.EnvRead Ω m X →
      loan X = some ℓ → ∃ p, (normσ Ω σ₀).loan ℓ = some p :=
    fun _ _ _ _ hl hX hℓ => hl.normσ_loan henv hrel₀ hX hℓ
  refine ⟨henv, hsep, hrel, hσl, ?_, ?_, hbind, fun _ _ hp => (normσ_loan_some hp).1,
    fun _ _ hb => (normσ_box_some hb).1⟩
  · intro m q hl
    rcases hl.normσ_reach henv with hr | ⟨X, ℓ, hX, hℓ, hu⟩
    · exact Reach.heapRead henv hsep hrel hr hl
    · obtain ⟨p, hp⟩ := hσl _ _ _ _ hl hX hℓ
      cases hsep.locUnique _ _ _ hl (.loan hX hℓ hp)
      obtain ⟨ρ', v, hreach, hread, hv⟩ := hu
      rcases hv with hv | hv
      · exact Reach.heapRead henv hsep hrel hreach (.loan hread hv hp)
      · obtain ⟨π', v_r, v_l, _, hr', _, hall⟩ := hreach.relLoc henv hrel
        cases LLBC.EnvRead.deterministic hr' hread
        have hok := (hall 1).localOK
        rcases borrowOf_cases hv with hex | ⟨τ, hsb⟩
        · cases v with
          | mutBorrow ℓ' w =>
              cases hex
              obtain ⟨π'', _, _, _, hσ, hh⟩ := hok.2
              rw [hp] at hσ
              cases hσ
              exact hh.mem_dom
          | resBorrow ℓ' τ =>
              cases hex
              obtain ⟨π'', _, _, _, hσ, hh, _⟩ := hok.2
              rw [hp] at hσ
              cases hσ
              exact hh.mem_dom
          | cyclicResBorrow ℓ' τ =>
              cases hex
              obtain ⟨π'', _, _, _, hσ, hh, _⟩ := hok.2
              rw [hp] at hσ
              cases hσ
              exact hh.mem_dom
          | cyclicMutBorrow ℓ' τ w => cases hv
          | lit | tuple | mutLoan | cyclicMutLoan | resLoan | cyclicResLoan | shrLoan
          | shrBorrow | box | adt | bot => cases hex
        · subst hsb
          obtain ⟨w, hw, _⟩ := henv.shrBorrowLoan _ _ ℓ τ X hread hX hℓ
          subst hw
          obtain ⟨π'', _, _, hσ, htgt⟩ := hok.2
          rw [hp] at hσ
          cases hσ
          obtain ⟨_, hh, _⟩ := htgt _ _ hX
          exact hh.mem_dom
  · intro b i hb
    obtain ⟨⟨ρ', w, hreach, hread⟩, _⟩ := normσ_box_some hb
    obtain ⟨_, v_r, v_l, _, hr', _, hall⟩ := hreach.relLoc henv hrel
    have he := LLBC.EnvRead.deterministic hr' hread
    subst he
    obtain ⟨i', _, _, _, hσ, hh⟩ := (hall 1).localOK.2
    rw [hb] at hσ
    cases hσ
    exact hh.mem_dom

end Norm

/-! ## Environments with a pushed binding -/

theorem EnvRead.cons_zero {b : LLBC.Binder} {w x : LLBC.Value} {X : LLBC.PathElems} :
    LLBC.EnvRead (Ω.cons b w) ⟨0, X⟩ x ↔ LLBC.Read w X x := by
  constructor
  · intro h
    cases h with
    | base hl hr =>
        have hl' : (Ω.cons b w).lookup 0 = _ := hl
        rw [lookup_cons_zero] at hl'
        cases hl'
        exact hr
  · intro h
    exact .base (by rw [lookup_cons_zero]) h

theorem EnvRead.cons_succ {b : LLBC.Binder} {w x : LLBC.Value} {i : Nat} {X : LLBC.PathElems} :
    LLBC.EnvRead (Ω.cons b w) ⟨i + 1, X⟩ x ↔ LLBC.EnvRead Ω ⟨i, X⟩ x := by
  constructor
  · intro h
    cases h with
    | base hl hr =>
        have hl' : (Ω.cons b w).lookup (i + 1) = _ := hl
        rw [lookup_cons_succ] at hl'
        exact .base hl' hr
  · intro h
    cases h with
    | base hl hr =>
        exact .base (by rw [lookup_cons_succ]; exact hl) hr

/-- Shift an old path past a pushed binding. -/
def shift (ρ : LLBC.Path) : LLBC.Path := ⟨ρ.pos + 1, ρ.projs⟩

theorem shift_snoc (ρ : LLBC.Path) (e : LLBC.PathElem) : shift (ρ ++ [e]) = shift ρ ++ [e] := rfl

theorem shift_append (ρ : LLBC.Path) (R : LLBC.PathElems) : shift (ρ ++ R) = shift ρ ++ R := rfl

theorem _root_.BorrowCheck.LLBC.EnvRead.shift {b : LLBC.Binder} {w x : LLBC.Value} {ρ : LLBC.Path}
    (h : LLBC.EnvRead Ω ρ x) : LLBC.EnvRead (Ω.cons b w) (Sim.shift ρ) x :=
  EnvRead.cons_succ.mpr h

/-- Reads of an environment with a pushed binding. -/
theorem EnvRead.cons_cases {b : LLBC.Binder} {w x : LLBC.Value} {ρ : LLBC.Path}
    (h : LLBC.EnvRead (Ω.cons b w) ρ x) :
    (∃ X, ρ = ⟨0, X⟩ ∧ LLBC.Read w X x) ∨
      (∃ ρ₀, ρ = Sim.shift ρ₀ ∧ LLBC.EnvRead Ω ρ₀ x) := by
  obtain ⟨i, X⟩ := ρ
  cases i with
  | zero => exact .inl ⟨X, rfl, EnvRead.cons_zero.mp h⟩
  | succ i => exact .inr ⟨⟨i, X⟩, rfl, EnvRead.cons_succ.mp h⟩

theorem InPlace.shift {b : LLBC.Binder} {w : LLBC.Value} {a c : LLBC.Path} {Pi : PathElems}
    (h : InPlace Ω a Pi c) : InPlace (Ω.cons b w) (Sim.shift a) Pi (Sim.shift c) := by
  induction h with
  | base hPi hρ =>
      subst hρ
      exact .base hPi rfl
  | field hread hf _ hPi ih => exact .field hread.shift hf ih hPi
  | transparentLoan hread ht _ ih => exact .transparentLoan hread.shift ht ih
  | mutLoan hl hb _ ih => exact .mutLoan hl.shift hb.shift ih
  | cyclicMutLoan hl hb _ ih => exact .cyclicMutLoan hl.shift hb.shift ih

theorem EnvRead.prefix {ρ : LLBC.Path} {R : LLBC.PathElems} {x : LLBC.Value}
    (h : LLBC.EnvRead Ω (ρ ++ R) x) : ∃ u, LLBC.EnvRead Ω ρ u ∧ LLBC.Read u R x := by
  cases h with
  | base hl hr =>
      obtain ⟨m, hm, hmx⟩ := Read.split hr
      exact ⟨m, .base hl hm, hmx⟩

/-! ## Plain values -/

/-- A plain value: literals, bottoms and shared borrows under tuples and ADTs.
    It holds no loan, no exclusive borrow and no box. -/
inductive Plain : LLBC.Value → Prop where
  | lit : ∀ {v : LLBC.Value} {lv : BC.Literal.Val}, v = .lit lv → Plain v
  | bot : ∀ {v : LLBC.Value} {τ : BC.Value}, v = .bot τ → Plain v
  | shrBorrow : ∀ {v : LLBC.Value} {ℓ : LLBC.LoanId} {τ : BC.Value}, v = .shrBorrow ℓ τ → Plain v
  | tuple : ∀ {v : LLBC.Value} {vs : List LLBC.Value}, v = .tuple vs → (∀ w ∈ vs, Plain w) →
      Plain v
  | adt : ∀ {v : LLBC.Value} {T : String} {c : Nat} {τs : List BC.Value} {vs : List LLBC.Value},
      v = .adt T c τs vs → (∀ w ∈ vs, Plain w) → Plain v

/-- A PL field projection as an LLBC path element. -/
def liftP : PathElem → LLBC.PathElem
  | .field i => .field i

theorem liftP_injective : Function.Injective liftP := by
  intro a b h
  cases a
  cases b
  cases h
  rfl

/-- The shape of a plain value. -/
theorem Plain.shape {w : LLBC.Value} (h : Plain w) :
    (∃ lv, w = .lit lv) ∨ (∃ τ, w = .bot τ) ∨ (∃ ℓ τ, w = .shrBorrow ℓ τ) ∨
      (∃ vs, w = .tuple vs ∧ ∀ u ∈ vs, Plain u) ∨
      (∃ T c τs vs, w = .adt T c τs vs ∧ ∀ u ∈ vs, Plain u) := by
  cases h with
  | lit hv => exact .inl ⟨_, hv⟩
  | bot hv => exact .inr (.inl ⟨_, hv⟩)
  | shrBorrow hv => exact .inr (.inr (.inl ⟨_, _, hv⟩))
  | tuple hv hall => exact .inr (.inr (.inr (.inl ⟨_, hv, hall⟩)))
  | adt hv hall => exact .inr (.inr (.inr (.inr ⟨_, _, _, _, hv, hall⟩)))

theorem Plain.read {w x : LLBC.Value} {X : LLBC.PathElems} (h : Plain w) (hr : LLBC.Read w X x) :
    Plain x ∧ ∃ Xl : PathElems, X = Xl.map liftP := by
  induction hr with
  | base hP hx =>
      subst hP hx
      exact ⟨h, [], rfl⟩
  | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv | cyclicResLoan hv =>
      subst hv
      rcases h.shape with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he, _⟩ | ⟨_, _, _, _, he, _⟩
      · cases he
      · cases he
      · cases he
      · cases he
      · cases he
  | fieldTuple hv hf hP _ ih =>
      subst hv hP
      rcases h.shape with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he, hall⟩ | ⟨_, _, _, _, he, _⟩
      · cases he
      · cases he
      · cases he
      · cases he
        obtain ⟨hx, Xl, hX⟩ := ih (hall _ (List.mem_of_getElem? hf))
        exact ⟨hx, .field _ :: Xl, by rw [hX]; rfl⟩
      · cases he
  | fieldAdt hv hf hP _ ih =>
      subst hv hP
      rcases h.shape with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he, _⟩ | ⟨_, _, _, _, he, hall⟩
      · cases he
      · cases he
      · cases he
      · cases he
      · cases he
        obtain ⟨hx, Xl, hX⟩ := ih (hall _ (List.mem_of_getElem? hf))
        exact ⟨hx, .field _ :: Xl, by rw [hX]; rfl⟩

theorem Plain.loan {w : LLBC.Value} (h : Plain w) : loan w = none := by
  rcases h.shape with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he, _⟩ | ⟨_, _, _, _, he, _⟩
  · subst he; rfl
  · subst he; rfl
  · subst he; rfl
  · subst he; rfl
  · subst he; rfl

theorem Plain.exclusive {w : LLBC.Value} (h : Plain w) : exclusive w = none := by
  rcases h.shape with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he, _⟩ | ⟨_, _, _, _, he, _⟩
  · subst he; rfl
  · subst he; rfl
  · subst he; rfl
  · subst he; rfl
  · subst he; rfl

theorem Plain.current {w : LLBC.Value} (h : Plain w) : current w = none := by
  rcases h.shape with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he, _⟩ | ⟨_, _, _, _, he, _⟩
  · subst he; rfl
  · subst he; rfl
  · subst he; rfl
  · subst he; rfl
  · subst he; rfl

theorem Plain.exclusiveLoan {w : LLBC.Value} (h : Plain w) : exclusiveLoan w = none := by
  rcases h.shape with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he, _⟩ | ⟨_, _, _, _, he, _⟩
  · subst he; rfl
  · subst he; rfl
  · subst he; rfl
  · subst he; rfl
  · subst he; rfl

/-- A plain value is none of the given non-plain shapes. -/
theorem Plain.ne {w : LLBC.Value} (h : Plain w) :
    (∀ b u, w ≠ .box b u) ∧ (∀ ℓ u, w ≠ .mutBorrow ℓ u) ∧
      (∀ ℓ τ u, w ≠ .cyclicMutBorrow ℓ τ u) ∧ ¬ TransparentLoan w ∧
      (∀ ℓ τ, w ≠ .resBorrow ℓ τ) ∧ (∀ ℓ τ, w ≠ .cyclicResBorrow ℓ τ) ∧
      (∀ ℓ τ, w ≠ .mutLoan ℓ τ) ∧ (∀ ℓ τ, w ≠ .cyclicMutLoan ℓ τ) := by
  rcases h.shape with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, he, _⟩ | ⟨_, _, _, _, he, _⟩
  · subst he
    simp [TransparentLoan]
  · subst he
    simp [TransparentLoan]
  · subst he
    simp [TransparentLoan]
  · subst he
    simp [TransparentLoan]
  · subst he
    simp [TransparentLoan]

theorem PPath.append_assoc (π : Path) (P Q : PathElems) : π ++ P ++ Q = π ++ (P ++ Q) := by
  show (⟨π.id_block, π.projs ++ P ++ Q⟩ : Path) = ⟨π.id_block, π.projs ++ (P ++ Q)⟩
  rw [List.append_assoc]

theorem PPath.append_nil (π : Path) : π ++ ([] : PathElems) = π := by
  show (⟨π.id_block, π.projs ++ []⟩ : Path) = π
  rw [List.append_nil]

/-- The relation follows field projections of the LLBC value. -/
theorem Rel.fields {n : Nat} {π : Path} {v_l : Value} {w x : LLBC.Value} (Xl : PathElems)
    (h : Rel D H Ω σ (n + 1) π v_l w) (hr : LLBC.Read w (Xl.map liftP) x) :
    ∃ x_l, Read v_l Xl x_l ∧ Rel D H Ω σ (n + 1) (π ++ Xl) x_l x := by
  induction Xl generalizing π v_l w with
  | nil =>
      cases read_nil_inv hr
      exact ⟨v_l, .empty rfl rfl, by rw [PPath.append_nil]; exact h⟩
  | cons e Q ih =>
      cases e with
      | field i =>
          cases w with
          | tuple vs =>
              obtain ⟨v_f, hf, hr'⟩ := read_tuple_inv hr
              obtain ⟨vs_l, hvl, hlen, hrel⟩ := h.tuple_inv
              subst hvl
              have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hf).1
              have hil : i < vs_l.length := hlen ▸ hi
              have hvf : vs[i] = v_f := (List.getElem?_eq_some_iff.mp hf).2
              have h' := hrel i hil
              rw [show vs[i]'(hlen ▸ hil) = v_f from hvf] at h'
              obtain ⟨x_l, hx, hxr⟩ := ih h' hr'
              refine ⟨x_l, .fieldTuple rfl (List.getElem?_eq_getElem hil) rfl hx, ?_⟩
              rw [PPath.append_assoc] at hxr
              exact hxr
          | adt T c τs vs =>
              obtain ⟨v_f, hf, hr'⟩ := read_adt_inv hr
              obtain ⟨vs_l, hvl, hlen, hrel⟩ := h.adt_inv
              subst hvl
              have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hf).1
              have hil : i < vs_l.length := hlen ▸ hi
              have hvf : vs[i] = v_f := (List.getElem?_eq_some_iff.mp hf).2
              have h' := hrel i hil
              rw [show vs[i]'(hlen ▸ hil) = v_f from hvf] at h'
              obtain ⟨x_l, hx, hxr⟩ := ih h' hr'
              refine ⟨x_l, .fieldAdt rfl (List.getElem?_eq_getElem hil) rfl hx, ?_⟩
              rw [PPath.append_assoc] at hxr
              exact hxr
          | lit | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow | shrBorrow | bot =>
              obtain ⟨j, hj, _⟩ := read_cons_inv hr
              simp [children] at hj
          | mutBorrow | cyclicMutBorrow | resLoan | cyclicResLoan | shrLoan | box =>
              obtain ⟨j, hj, hc, _⟩ := read_cons_inv hr
              simp only [children, List.length_singleton, Nat.lt_one_iff] at hj
              subst hj
              simp [childPath, liftP] at hc

/-! ## Pushing a root holding a plain value -/

theorem _root_.BorrowCheck.LLBC.EnvRead.unshift {b : LLBC.Binder} {w x : LLBC.Value}
    {ρ : LLBC.Path} (h : LLBC.EnvRead (Ω.cons b w) (Sim.shift ρ) x) : LLBC.EnvRead Ω ρ x :=
  EnvRead.cons_succ.mp h

theorem shift_inj {a c : LLBC.Path} (h : shift a = shift c) : a = c := by
  obtain ⟨i, P⟩ := a
  obtain ⟨j, Q⟩ := c
  simp only [shift, LLBC.Path.mk.injEq, Nat.add_right_cancel_iff] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem shift_ne_zero {a : LLBC.Path} {X : LLBC.PathElems} : shift a ≠ ⟨0, X⟩ := by
  intro h
  simp [shift] at h

theorem HasField.of_read {u y : LLBC.Value} {i : Nat} (h : LLBC.Read u [.field i] y) :
    HasField u i := by
  cases h with
  | base hP => cases hP
  | fieldTuple hv hf hP _ =>
      cases hP
      exact .inl ⟨_, hv, (List.getElem?_eq_some_iff.mp hf).1⟩
  | fieldAdt hv hf hP _ =>
      cases hP
      exact .inr ⟨_, _, _, _, hv, (List.getElem?_eq_some_iff.mp hf).1⟩
  | derefBox _ hP | mutBorrow _ hP | shrLoan _ hP | cyclicMutBorrow _ hP | resLoan _ hP
  | cyclicResLoan _ hP => cases hP

/-- A field path below a readable location is in place. -/
theorem InPlace.ofFields (Pi : PathElems) {a : LLBC.Path} {x : LLBC.Value}
    (h : LLBC.EnvRead Ω (a ++ Pi.map liftP) x) : InPlace Ω a Pi (a ++ Pi.map liftP) := by
  induction Pi generalizing a with
  | nil => exact .base rfl (by rw [List.map_nil, Sim.Path.append_nil])
  | cons e Pi ih =>
      cases e with
      | field i =>
          have h' : LLBC.EnvRead Ω (a ++ [LLBC.PathElem.field i] ++ Pi.map liftP) x := by
            rw [Sim.Path.append_assoc]
            exact h
          obtain ⟨u, hu, hux⟩ := EnvRead.prefix h
          obtain ⟨m, hm, _⟩ := Read.split (P := [LLBC.PathElem.field i]) hux
          have hin := ih h'
          rw [Sim.Path.append_assoc] at hin
          exact .field hu (HasField.of_read hm) hin rfl

theorem BorrowDep.push {b : LLBC.Binder} {w : LLBC.Value} (hpl : Plain w) {ℓ ℓ' : LLBC.LoanId}
    {k : Nat} (h : BorrowDep (Ω.cons b w) ℓ ℓ' k) : BorrowDep Ω ℓ ℓ' k := by
  induction h with
  | borrow hread hcur hpath hex hk =>
      rcases EnvRead.cons_cases hread with ⟨X, _, hX⟩ | ⟨ρ₀, rfl, h₀⟩
      · rw [(hpl.read hX).1.current] at hcur
        cases hcur
      · exact .borrow h₀ hcur hpath hex hk
  | loan hread hcur hpath hex hk =>
      rcases EnvRead.cons_cases hread with ⟨X, _, hX⟩ | ⟨ρ₀, rfl, h₀⟩
      · rw [(hpl.read hX).1.current] at hcur
        cases hcur
      · exact .loan h₀ hcur hpath hex hk
  | trans _ _ hn ih₁ ih₂ => exact .trans ih₁ ih₂ hn

theorem EnvInv.push {b : LLBC.Binder} {w : LLBC.Value} (h : EnvInv D Ω) (hpl : Plain w)
    (hwf : LayoutWf D w)
    (hsbc : ∀ X ℓ τ, LLBC.Read w X (.shrBorrow ℓ τ) → ∀ ρ_l v, LLBC.EnvRead Ω ρ_l v →
      loan v = some ℓ → ∃ u, v = .shrLoan ℓ u ∧ u.Compatible D τ) :
    EnvInv D (Ω.cons b w) where
  layoutWf b' u hm := by
    simp only [LLBC.Env.cons, LLBC.Env.bindings, List.filterMap_cons, List.mem_cons,
      Prod.mk.injEq] at hm
    rcases hm with ⟨_, rfl⟩ | hm
    · exact hwf
    · exact h.layoutWf b' u hm
  loanUnique ρ ρ' v v' ℓ hr hr' hl hl' := by
    rcases EnvRead.cons_cases hr with ⟨X, _, hX⟩ | ⟨ρ₀, rfl, h₀⟩
    · rw [(hpl.read hX).1.loan] at hl
      cases hl
    rcases EnvRead.cons_cases hr' with ⟨X, _, hX⟩ | ⟨ρ₀', rfl, h₀'⟩
    · rw [(hpl.read hX).1.loan] at hl'
      cases hl'
    rw [h.loanUnique _ _ _ _ _ h₀ h₀' hl hl']
  exclusiveUnique ρ ρ' v v' ℓ hr hr' hl hl' := by
    rcases EnvRead.cons_cases hr with ⟨X, _, hX⟩ | ⟨ρ₀, rfl, h₀⟩
    · rw [(hpl.read hX).1.exclusive] at hl
      cases hl
    rcases EnvRead.cons_cases hr' with ⟨X, _, hX⟩ | ⟨ρ₀', rfl, h₀'⟩
    · rw [(hpl.read hX).1.exclusive] at hl'
      cases hl'
    rw [h.exclusiveUnique _ _ _ _ _ h₀ h₀' hl hl']
  exclusiveLoanLinked ρ v_l ℓ hr hl := by
    rcases EnvRead.cons_cases hr with ⟨X, _, hX⟩ | ⟨ρ₀, rfl, h₀⟩
    · rw [(hpl.read hX).1.exclusiveLoan] at hl
      cases hl
    obtain ⟨ρ', v_b, hb, hlink⟩ := h.exclusiveLoanLinked _ _ _ h₀ hl
    exact ⟨shift ρ', v_b, hb.shift, hlink⟩
  exclusiveLinked ρ v_b ℓ hr hl := by
    rcases EnvRead.cons_cases hr with ⟨X, _, hX⟩ | ⟨ρ₀, rfl, h₀⟩
    · rw [(hpl.read hX).1.exclusive] at hl
      cases hl
    obtain ⟨ρ', v_l, hl', hlink⟩ := h.exclusiveLinked _ _ _ h₀ hl
    exact ⟨shift ρ', v_l, hl'.shift, hlink⟩
  shrBorrowLoan ρ_b ρ_l ℓ τ v_l hb hl hloan := by
    rcases EnvRead.cons_cases hl with ⟨X, _, hX⟩ | ⟨ρ₀, rfl, h₀⟩
    · rw [(hpl.read hX).1.loan] at hloan
      cases hloan
    rcases EnvRead.cons_cases hb with ⟨X, _, hX⟩ | ⟨ρ₁, rfl, h₁⟩
    · exact hsbc X ℓ τ hX _ _ h₀ hloan
    · exact h.shrBorrowLoan _ _ _ _ _ h₁ h₀ hloan
  boxUnique ρ ρ' id_box v w' hr hr' := by
    rcases EnvRead.cons_cases hr with ⟨X, _, hX⟩ | ⟨ρ₀, rfl, h₀⟩
    · exact absurd rfl ((hpl.read hX).1.ne.1 _ _)
    rcases EnvRead.cons_cases hr' with ⟨X, _, hX⟩ | ⟨ρ₀', rfl, h₀'⟩
    · exact absurd rfl ((hpl.read hX).1.ne.1 _ _)
    rw [h.boxUnique _ _ _ _ _ h₀ h₀']
  acyclic ℓ k hd := h.acyclic ℓ k (BorrowDep.push hpl hd)

section Push

variable {Ω_l : Env} {tmp : String} {φ : BlockId} {w : LLBC.Value}

theorem Loc.push_cases (hpl : Plain w) {ρ : LLBC.Path} {q : Path}
    (h : Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) w) σ ρ q) :
    (∃ Xl : PathElems, ρ = ⟨0, Xl.map liftP⟩ ∧ q = ⟨φ, Xl⟩) ∨
      (∃ ρ₀, ρ = shift ρ₀ ∧ Loc Ω_l Ω σ ρ₀ q) := by
  induction h with
  | binder hm hρ hπ =>
      subst hρ hπ
      cases hm with
      | here h1 _ hi =>
          cases h1
          subst hi
          exact .inl ⟨[], rfl, rfl⟩
      | frame h1 => cases h1
      | binder h1 h2 hm' hi =>
          cases h1
          cases h2
          subst hi
          exact .inr ⟨_, rfl, .binder hm' rfl rfl⟩
      | anon h2 => cases h2
  | loan hread hloan hσ =>
      rcases EnvRead.cons_cases hread with ⟨X, _, hX⟩ | ⟨ρ₀, rfl, h₀⟩
      · rw [(hpl.read hX).1.loan] at hloan
        cases hloan
      · exact .inr ⟨ρ₀, rfl, .loan h₀ hloan hσ⟩
  | mutBorrow hread hσ hρ =>
      subst hρ
      rcases EnvRead.cons_cases hread with ⟨X, _, hX⟩ | ⟨ρ₀, rfl, h₀⟩
      · exact absurd rfl ((hpl.read hX).1.ne.2.1 _ _)
      · exact .inr ⟨_, rfl, .mutBorrow h₀ hσ rfl⟩
  | cyclicMutBorrow hread hσ hρ =>
      subst hρ
      rcases EnvRead.cons_cases hread with ⟨X, _, hX⟩ | ⟨ρ₀, rfl, h₀⟩
      · exact absurd rfl ((hpl.read hX).1.ne.2.2.1 _ _ _)
      · exact .inr ⟨_, rfl, .cyclicMutBorrow h₀ hσ rfl⟩
  | box hread hσ hρ hπ =>
      subst hρ
      rcases EnvRead.cons_cases hread with ⟨X, _, hX⟩ | ⟨ρ₀, rfl, h₀⟩
      · exact absurd rfl ((hpl.read hX).1.ne.1 _ _)
      · exact .inr ⟨_, rfl, .box h₀ hσ rfl hπ⟩
  | @field ρ₁ ρ₂ π₁ π₂ v i _ hread hf hρ hπ ih =>
      subst hρ hπ
      rcases ih with ⟨Xl, rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · refine .inl ⟨Xl ++ [.field i], ?_, rfl⟩
        show (⟨0, Xl.map liftP ++ [LLBC.PathElem.field i]⟩ : LLBC.Path) = _
        simp [liftP]
      · exact .inr ⟨_, rfl, .field h₀ hread.unshift hf rfl rfl⟩
  | transparentLoan _ hread ht hρ ih =>
      subst hρ
      rcases ih with ⟨Xl, rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · exact absurd ht (hpl.read (EnvRead.cons_zero.mp hread)).1.ne.2.2.2.1
      · exact .inr ⟨_, rfl, .transparentLoan h₀ hread.unshift ht rfl⟩

theorem Reach.push_cases (hpl : Plain w)
    (hreach : ∀ X ℓ τ, LLBC.Read w X (.shrBorrow ℓ τ) → ∀ ρ_l u,
      LLBC.EnvRead Ω ρ_l (.shrLoan ℓ u) → Reach Ω (ρ_l ++ [LLBC.PathElem.loan]))
    {ρ : LLBC.Path} (h : Reach (Ω.cons (.named tmp) w) ρ) :
    (∃ X, ρ = ⟨0, X⟩) ∨ (∃ ρ₀, ρ = shift ρ₀ ∧ Reach Ω ρ₀) := by
  induction h with
  | @root ρ i x v hget hρ =>
      subst hρ
      cases i with
      | zero => exact .inl ⟨[], rfl⟩
      | succ i =>
          simp only [LLBC.Env.cons, List.getElem?_cons_succ] at hget
          exact .inr ⟨⟨i, []⟩, rfl, .root hget rfl⟩
  | child _ hread hstep he hρ ih =>
      subst hρ
      rcases ih with ⟨X, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl, .child h₀ hread.unshift hstep he rfl⟩
  | mutLoan _ hread hb hρ ih =>
      subst hρ
      rcases ih with ⟨X, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · exact absurd rfl ((hpl.read (EnvRead.cons_zero.mp hread)).1.ne.2.2.2.2.2.2.1 _ _)
      · rcases EnvRead.cons_cases hb with ⟨X, _, hX⟩ | ⟨ρ_b, rfl, hb₀⟩
        · exact absurd rfl ((hpl.read hX).1.ne.2.1 _ _)
        · exact .inr ⟨_, rfl, .mutLoan h₀ hread.unshift hb₀ rfl⟩
  | cyclicMutLoan _ hread hb hρ ih =>
      subst hρ
      rcases ih with ⟨X, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · exact absurd rfl ((hpl.read (EnvRead.cons_zero.mp hread)).1.ne.2.2.2.2.2.2.2 _ _)
      · rcases EnvRead.cons_cases hb with ⟨X, _, hX⟩ | ⟨ρ_b, rfl, hb₀⟩
        · exact absurd rfl ((hpl.read hX).1.ne.2.2.1 _ _ _)
        · exact .inr ⟨_, rfl, .cyclicMutLoan h₀ hread.unshift hb₀ rfl⟩
  | shrBorrow _ hread hl hρ ih =>
      subst hρ
      rcases EnvRead.cons_cases hl with ⟨X, _, hX⟩ | ⟨ρ_l, rfl, hl₀⟩
      · exact absurd (.inl ⟨_, _, rfl⟩) (hpl.read hX).1.ne.2.2.2.1
      · rcases ih with ⟨X, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
        · exact .inr ⟨_, rfl, hreach X _ _ (EnvRead.cons_zero.mp hread) _ _ hl₀⟩
        · exact .inr ⟨_, rfl, .shrBorrow h₀ hread.unshift hl₀ rfl⟩
  | resBorrow _ hread hl hρ ih =>
      subst hρ
      rcases ih with ⟨X, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · exact absurd rfl ((hpl.read (EnvRead.cons_zero.mp hread)).1.ne.2.2.2.2.1 _ _)
      · rcases EnvRead.cons_cases hl with ⟨X, _, hX⟩ | ⟨ρ_l, rfl, hl₀⟩
        · exact absurd (.inr (.inl ⟨_, _, _, rfl⟩)) (hpl.read hX).1.ne.2.2.2.1
        · exact .inr ⟨_, rfl, .resBorrow h₀ hread.unshift hl₀ rfl⟩
  | cyclicResBorrow _ hread hl hρ ih =>
      subst hρ
      rcases ih with ⟨X, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · exact absurd rfl ((hpl.read (EnvRead.cons_zero.mp hread)).1.ne.2.2.2.2.2.1 _ _)
      · rcases EnvRead.cons_cases hl with ⟨X, _, hX⟩ | ⟨ρ_l, rfl, hl₀⟩
        · exact absurd (.inr (.inr ⟨_, _, _, rfl⟩)) (hpl.read hX).1.ne.2.2.2.1
        · exact .inr ⟨_, rfl, .cyclicResBorrow h₀ hread.unshift hl₀ rfl⟩

theorem LocalOK.push {b : LLBC.Binder} {blk : Block} {q : Path} {x_l : Value} {u : LLBC.Value}
    (hok : LocalOK D H Ω σ q x_l u) (hpl : Plain w) (hφ : φ ∉ H.dom) :
    LocalOK D (H.update φ blk) (Ω.cons b w) σ q x_l u :=
  hok.transportH (R := fun a c => a = c) (.refl rfl) (LayRel.refl u) (fun _ _ h => h)
    (fun _ _ h => h) (fun _ _ _ _ _ hb => ⟨_, _, hb.shift⟩)
    (fun _ _ _ _ _ _ hb => ⟨_, _, _, hb.shift⟩) (fun _ _ _ _ _ _ hl => ⟨_, _, _, hl.shift⟩)
    (fun _ _ _ _ _ _ hl => ⟨_, _, _, hl.shift⟩)
    (fun _ _ _ _ _ hsl => by
      rcases EnvRead.cons_cases hsl with ⟨X, _, hX⟩ | ⟨ρ₀, rfl, h₀⟩
      · exact absurd (.inl ⟨_, _, rfl⟩) (hpl.read hX).1.ne.2.2.2.1
      · exact ⟨_, _, h₀⟩)
    (fun _ _ _ _ _ _ hh => hh.update_fresh hφ) (fun _ _ _ _ _ _ _ _ _ hh => hh.update_fresh hφ)
    (fun _ _ _ _ _ _ hh => hh.update_fresh hφ) (fun _ _ _ _ _ _ hh => hh.update_fresh hφ)
    (fun _ _ _ _ _ _ hh => hh.update_fresh hφ)

/-- Pushing a root that holds a plain value related to `v_l` in a fresh PL
    block. -/
theorem NInv.push (h : NInv D H Ω_l Ω σ) {v_l : Value} (hφ : φ ∉ H.dom) (hpl : Plain w)
    (hwf : LayoutWf D w) (hw : Rel D H Ω σ 1 ⟨φ, []⟩ v_l w)
    (hsbc : ∀ X ℓ τ, LLBC.Read w X (.shrBorrow ℓ τ) → ∀ ρ_l v, LLBC.EnvRead Ω ρ_l v →
      loan v = some ℓ → ∃ u, v = .shrLoan ℓ u ∧ u.Compatible D τ)
    (hreach : ∀ X ℓ τ, LLBC.Read w X (.shrBorrow ℓ τ) → ∀ ρ_l u,
      LLBC.EnvRead Ω ρ_l (.shrLoan ℓ u) → Reach Ω (ρ_l ++ [LLBC.PathElem.loan])) :
    EnvInv D (Ω.cons (.named tmp) w) ∧
      Separated (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) w) σ ∧
      ∀ n, EnvRel D (H.update φ (.value v_l)) (Ω.cons (.named tmp) w) σ n
        (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) w) := by
  have henv : EnvInv D (Ω.cons (.named tmp) w) := h.env.push hpl hwf hsbc
  refine ⟨henv, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ρ π π' hl hl'
    rcases Loc.push_cases hpl hl with ⟨Xl, rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
    · rcases Loc.push_cases hpl hl' with ⟨Xl', he, rfl⟩ | ⟨ρ₀', he, _⟩
      · simp only [LLBC.Path.mk.injEq, true_and] at he
        rw [(List.map_injective_iff.mpr liftP_injective) he]
      · exact absurd he.symm shift_ne_zero
    · rcases Loc.push_cases hpl hl' with ⟨Xl', he, _⟩ | ⟨ρ₀', he, h₀'⟩
      · exact absurd he shift_ne_zero
      · cases shift_inj he
        exact h.sep.locUnique _ _ _ h₀ h₀'
  · intro ρ ρ' π Pi v v' hl hl' hr hr' hc hc'
    rcases Loc.push_cases hpl hl with ⟨A, rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
    · rcases Loc.push_cases hpl hl' with ⟨B, rfl, hB⟩ | ⟨ρ₀', rfl, h₀'⟩
      · have hB' : B = A ++ Pi := by
          have := congrArg Path.projs hB
          exact this.symm
        subst hB'
        have hin := InPlace.ofFields (Ω := Ω.cons (.named tmp) w)
          (a := ⟨0, A.map liftP⟩) Pi (x := v') (by
            show LLBC.EnvRead _ ⟨0, A.map liftP ++ Pi.map liftP⟩ v'
            rw [← List.map_append]
            exact hr')
        show InPlace _ _ Pi ⟨0, (A ++ Pi).map liftP⟩
        rw [List.map_append]
        exact hin
      · exact absurd (h.dom _ _ h₀') hφ
    · rcases Loc.push_cases hpl hl' with ⟨B, rfl, hB⟩ | ⟨ρ₀', rfl, h₀'⟩
      · have hb := h.dom _ _ h₀
        have : π.id_block = φ := congrArg Path.id_block hB
        exact absurd (this ▸ hb) hφ
      · exact (h.sep.inPlace _ _ _ _ _ _ h₀ h₀' hr.unshift hr'.unshift hc hc').shift
  · intro b i x hb hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact hφ (h.boxDom _ _ hb)
    · exact h.sep.boxFresh _ _ _ hb hm
  · show ((EnvElem.binding tmp φ :: Ω_l).filterMap _).Nodup
    rw [List.filterMap_cons]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, h.sep.blocksDistinct⟩
    obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hm
    cases e with
    | binding y j =>
        cases hfe
        exact hφ (h.bind _ _ he)
    | frame => cases hfe
  · refine EnvRel.ofLocal henv (.binder ((h.rel 1).aligned) rfl rfl) fun ρ q hr hl => ?_
    rcases Loc.push_cases hpl hl with ⟨Xl, rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
    · obtain ⟨u, hu⟩ := hr.read
      obtain ⟨x_l, hx, hrel⟩ := Rel.fields (n := 0) Xl hw (EnvRead.cons_zero.mp hu)
      refine ⟨u, x_l, hu, .base rfl (Heap.lookup_update_self _ _ _) hx, ?_⟩
      exact LocalOK.push hrel.localOK hpl hφ
    · rcases Reach.push_cases hpl hreach hr with ⟨X, he⟩ | ⟨ρ₁, he, hr₀⟩
      · exact absurd he shift_ne_zero
      · cases shift_inj he
        obtain ⟨v_r, x_l, hv, hh, hok, _⟩ := Reach.localOK h.env h.sep h.rel hr₀ h₀
        exact ⟨v_r, x_l, hv.shift, hh.update_fresh hφ, hok.push hpl hφ⟩

end Push

end BorrowCheck.PL.Sim

end
