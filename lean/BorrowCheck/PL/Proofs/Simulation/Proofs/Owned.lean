module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.LoanFresh

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Storage owned by an overwritable value

If an overwritable value `v₀` is stored at `ρ₀` with PL location `q₀`, every
LLBC location whose PL location extends `q₀` is in the in-place region of `ρ₀`
(fields and shared loans below `ρ₀`), or reaches it through a chain of loans
(transparent-loan contents and borrow contents of (cyclic) mutable loans).
This is what makes overwriting or freeing the PL storage of `v₀` safe. -/

variable {D : BC.DeclCtx} {Ω : LLBC.Env} {σ : IdSubst}

/-- An in-place path element: a field or a loan entry. -/
def IPElem : LLBC.PathElem → Prop
  | .field _ => True
  | .loan => True
  | _ => False

/-- A path of in-place elements. -/
def IPElems (X : LLBC.PathElems) : Prop := ∀ e ∈ X, IPElem e

/-- `ρ` is in the in-place region below `ρ₀`. -/
def InReg (ρ₀ ρ : LLBC.Path) : Prop := ∃ X, IPElems X ∧ ρ = ρ₀ ++ X

theorem IPElems.nil : IPElems [] := fun _ h => by cases h

theorem IPElems.snoc {X : LLBC.PathElems} {e : LLBC.PathElem} (h : IPElems X) (he : IPElem e) :
    IPElems (X ++ [e]) := by
  intro e' hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h e' hm
  · rw [List.mem_singleton.mp hm]
    exact he

theorem InReg.self (ρ₀ : LLBC.Path) : InReg ρ₀ ρ₀ := ⟨[], .nil, by rw [Sim.Path.append_nil]⟩

theorem InReg.snoc {ρ₀ ρ : LLBC.Path} {e : LLBC.PathElem} (h : InReg ρ₀ ρ) (he : IPElem e) :
    InReg ρ₀ (ρ ++ [e]) := by
  obtain ⟨X, hX, rfl⟩ := h
  exact ⟨X ++ [e], hX.snoc he, by rw [Sim.Path.append_assoc]⟩

/-- An element of the region ending with a non-in-place element is the root. -/
theorem InReg.eq_of_snoc {ρ₀ ρ : LLBC.Path} {e : LLBC.PathElem} (h : InReg ρ₀ (ρ ++ [e]))
    (he : ¬ IPElem e) : ρ ++ [e] = ρ₀ := by
  obtain ⟨X, hX, hρ⟩ := h
  rcases List.eq_nil_or_concat X with hX' | ⟨X', e', hX'⟩
  · subst hX'
    rw [hρ, Sim.Path.append_nil]
  · subst hX'
    rw [List.concat_eq_append, ← Sim.Path.append_assoc] at hρ
    obtain ⟨_, he'⟩ := Path.snoc_inj hρ
    subst he'
    exact absurd (hX e (by simp)) he

/-- A storage step: the content of a transparent loan, or the content of the
    borrow of a (cyclic) mutable loan. -/
inductive SStep (Ω : LLBC.Env) : LLBC.Path → LLBC.Path → Prop where
  | loan : ∀ {a b : LLBC.Path} {v : LLBC.Value},
      LLBC.EnvRead Ω a v → TransparentLoan v → b = a ++ [LLBC.PathElem.loan] → SStep Ω a b
  | mutLoan : ∀ {a ρ_b b : LLBC.Path} {ℓ : LLBC.LoanId} {τ : BC.Value} {w : LLBC.Value},
      LLBC.EnvRead Ω a (.mutLoan ℓ τ) → LLBC.EnvRead Ω ρ_b (.mutBorrow ℓ w) →
      b = ρ_b ++ [LLBC.PathElem.deref] → SStep Ω a b
  | cyclicMutLoan : ∀ {a ρ_b b : LLBC.Path} {ℓ : LLBC.LoanId} {τ τ_b : BC.Value}
      {w : LLBC.Value},
      LLBC.EnvRead Ω a (.cyclicMutLoan ℓ τ) → LLBC.EnvRead Ω ρ_b (.cyclicMutBorrow ℓ τ_b w) →
      b = ρ_b ++ [LLBC.PathElem.cycle] → SStep Ω a b

/-! ## Overwritable values -/

theorem _root_.BorrowCheck.LLBC.Overwritable.inv {Ω₀ : LLBC.Env} {u : LLBC.Value} (h : LLBC.Overwritable Ω₀ u) :
    ConcreteCell u ∨ ∃ ℓ w, u = .shrLoan ℓ w ∧ Ω₀.NoSharedBorrowFor ℓ ∧
      LLBC.Overwritable Ω₀ w := by
  cases h with
  | lit hv | bot hv | tuple hv | adt hv | box hv | mutBorrow hv | shrBorrow hv
  | cyclicMutBorrow hv | resBorrow hv | cyclicResBorrow hv | fnPtr hv =>
      subst hv
      exact .inl trivial
  | shrLoan hv hno hw =>
      subst hv
      exact .inr ⟨_, _, rfl, hno, hw⟩

theorem _root_.BorrowCheck.LLBC.Overwritable.child {Ω₀ : LLBC.Env} {u x : LLBC.Value} {e : LLBC.PathElem}
    (h : LLBC.Overwritable Ω₀ u) (hr : LLBC.Read u [e] x) (he : IPElem e) :
    LLBC.Overwritable Ω₀ x := by
  cases hr with
  | base hP => cases hP
  | derefBox _ hP | mutBorrow _ hP | cyclicMutBorrow _ hP =>
      cases hP
      exact he.elim
  | shrLoan hv hP hQ =>
      subst hv
      cases hP
      cases read_nil_inv hQ
      rcases h.inv with hc | ⟨ℓ', w, hw, _, hw'⟩
      · exact hc.elim
      · cases hw
        exact hw'
  | resLoan hv _ _ | cyclicResLoan hv _ _ =>
      subst hv
      rcases h.inv with hc | ⟨ℓ', w, hw, _, _⟩
      · exact hc.elim
      · cases hw
  | fieldTuple hv hf hP hQ =>
      subst hv
      cases hP
      cases read_nil_inv hQ
      cases h with
      | tuple hv' hall =>
          cases hv'
          exact hall _ (List.mem_of_getElem? hf)
      | lit hv' | bot hv' | adt hv' | box hv' | mutBorrow hv' | shrBorrow hv'
      | cyclicMutBorrow hv' | resBorrow hv' | cyclicResBorrow hv' | shrLoan hv' | fnPtr hv' =>
          cases hv'
  | fieldAdt hv hf hP hQ =>
      subst hv
      cases hP
      cases read_nil_inv hQ
      cases h with
      | adt hv' hall =>
          cases hv'
          exact hall _ (List.mem_of_getElem? hf)
      | lit hv' | bot hv' | tuple hv' | box hv' | mutBorrow hv' | shrBorrow hv'
      | cyclicMutBorrow hv' | resBorrow hv' | cyclicResBorrow hv' | shrLoan hv' | fnPtr hv' =>
          cases hv'

theorem _root_.BorrowCheck.LLBC.Overwritable.read_ip {Ω₀ : LLBC.Env} {u x : LLBC.Value} {X : LLBC.PathElems}
    (h : LLBC.Overwritable Ω₀ u) (hr : LLBC.Read u X x) (hX : IPElems X) :
    LLBC.Overwritable Ω₀ x := by
  induction X generalizing u with
  | nil =>
      cases read_nil_inv hr
      exact h
  | cons e Q ih =>
      obtain ⟨m, hm, hmx⟩ := Read.split (P := [e]) (Q := Q) hr
      exact ih (h.child hm (hX e (by simp))) hmx (fun e' he' => hX e' (by simp [he']))

/-- The concrete cell at the bottom of the shared-loan wrappers of an
    overwritable value, at the same PL location. -/
theorem _root_.BorrowCheck.LLBC.Overwritable.root {Ω_l : Env} {Ω₀ : LLBC.Env} {u : LLBC.Value}
    (h : LLBC.Overwritable Ω₀ u) {ρ : LLBC.Path} {q : Path} (hr : LLBC.EnvRead Ω ρ u)
    (hl : Loc Ω_l Ω σ ρ q) :
    ∃ L c, IPElems L ∧ LLBC.EnvRead Ω (ρ ++ L) c ∧ ConcreteCell c ∧ Loc Ω_l Ω σ (ρ ++ L) q := by
  induction h generalizing ρ with
  | lit hv | bot hv | tuple hv | adt hv | box hv | mutBorrow hv | shrBorrow hv
  | cyclicMutBorrow hv | resBorrow hv | cyclicResBorrow hv | fnPtr hv =>
      subst hv
      rw [← Sim.Path.append_nil ρ] at hr hl
      exact ⟨[], _, .nil, hr, trivial, hl⟩
  | shrLoan hv _ _ ih =>
      subst hv
      have hc : LLBC.EnvRead Ω (ρ ++ [LLBC.PathElem.loan]) _ :=
        hr.append (.shrLoan rfl rfl (.base rfl rfl))
      obtain ⟨L, c, hL, hrc, hcc, hlc⟩ :=
        ih hc (.transparentLoan hl hr (.inl ⟨_, _, rfl⟩) rfl)
      refine ⟨LLBC.PathElem.loan :: L, c, ?_, ?_, hcc, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with he | he
        · rw [he]
          trivial
        · exact hL e he
      · rw [Sim.Path.append_assoc] at hrc
        exact hrc
      · rw [Sim.Path.append_assoc] at hlc
        exact hlc

/-- In-place containment from an overwritable cell stays in its region. -/
theorem InPlace.inReg {Ω₀ : LLBC.Env} {ρ₀ a b : LLBC.Path} {Pi : PathElems}
    (hin : InPlace Ω a Pi b) (ha : InReg ρ₀ a) (hov : ∃ u, LLBC.EnvRead Ω a u ∧
      LLBC.Overwritable Ω₀ u) : InReg ρ₀ b := by
  induction hin with
  | base _ hρ =>
      subst hρ
      exact ha
  | field hread hf _ _ ih =>
      obtain ⟨u, hu, hov'⟩ := hov
      cases LLBC.EnvRead.deterministic hread hu
      obtain ⟨w, hw⟩ := hf.read
      exact ih (ha.snoc trivial) ⟨w, hu.append hw, hov'.child hw trivial⟩
  | transparentLoan hread ht _ ih =>
      obtain ⟨u, hu, hov'⟩ := hov
      cases LLBC.EnvRead.deterministic hread hu
      obtain ⟨w, hw⟩ := ht.read
      exact ih (ha.snoc trivial) ⟨w, hu.append hw, hov'.child hw trivial⟩
  | mutLoan hread =>
      obtain ⟨u, hu, hov'⟩ := hov
      cases LLBC.EnvRead.deterministic hread hu
      rcases hov'.inv with hc | ⟨_, _, hw, _⟩
      · exact hc.elim
      · cases hw
  | cyclicMutLoan hread =>
      obtain ⟨u, hu, hov'⟩ := hov
      cases LLBC.EnvRead.deterministic hread hu
      rcases hov'.inv with hc | ⟨_, _, hw, _⟩
      · exact hc.elim
      · cases hw

/-! ## The ownership claim -/

/-- Every location stored inside the PL location `q₀` of an overwritable value at
    `ρ₀` reaches the in-place region of `ρ₀` by storage steps. -/
theorem Separated.owned {Ω_l : Env} (henv : EnvInv D Ω) (hsep : Separated Ω_l Ω σ)
    (hσl : ∀ m q X ℓ, Loc Ω_l Ω σ m q → LLBC.EnvRead Ω m X → loan X = some ℓ →
      ∃ p, σ.loan ℓ = some p)
    {Ω₀ : LLBC.Env} {ρ₀ : LLBC.Path} {q₀ : Path} {v₀ : LLBC.Value}
    (h0 : LLBC.EnvRead Ω ρ₀ v₀) (hov : LLBC.Overwritable Ω₀ v₀) (hl0 : Loc Ω_l Ω σ ρ₀ q₀) :
    ∀ m (Y : PathElems) x, Loc Ω_l Ω σ m (q₀ ++ Y) → LLBC.EnvRead Ω m x →
      ∃ m', Relation.ReflTransGen (SStep Ω) m m' ∧ InReg ρ₀ m' := by
  intro m
  induction m using (ZStep.wf henv).induction with
  | _ m ih =>
      intro Y x hl hx
      by_cases hc : ConcreteCell x
      · obtain ⟨L, c, hL, hrc, hcc, hlc⟩ := hov.root h0 hl0
        have hovc := hov.read_ip (EnvRead.split h0 hrc) hL
        have hin := hsep.inPlace _ m q₀ Y c x hlc hl hrc hx hcc hc
        exact ⟨m, .refl, hin.inReg ⟨L, hL, rfl⟩ ⟨c, hrc, hovc⟩⟩
      · cases x with
        | lit | tuple | adt | bot | mutBorrow | cyclicMutBorrow | resBorrow | cyclicResBorrow
        | shrBorrow | box | fnPtr =>
            exact (hc trivial).elim
        | shrLoan ℓ w =>
            have ht : TransparentLoan (.shrLoan ℓ w) := .inl ⟨_, _, rfl⟩
            obtain ⟨m', hm', hin⟩ := ih _ (.loan hx ht rfl) Y w
              (.transparentLoan hl hx ht rfl) (hx.append (.shrLoan rfl rfl (.base rfl rfl)))
            exact ⟨m', .head (.loan hx ht rfl) hm', hin⟩
        | resLoan ℓ w τ =>
            have ht : TransparentLoan (.resLoan ℓ w τ) := .inr (.inl ⟨_, _, _, rfl⟩)
            obtain ⟨m', hm', hin⟩ := ih _ (.loan hx ht rfl) Y w
              (.transparentLoan hl hx ht rfl) (hx.append (.resLoan rfl rfl (.base rfl rfl)))
            exact ⟨m', .head (.loan hx ht rfl) hm', hin⟩
        | cyclicResLoan ℓ τ w =>
            have ht : TransparentLoan (.cyclicResLoan ℓ τ w) := .inr (.inr ⟨_, _, _, rfl⟩)
            obtain ⟨m', hm', hin⟩ := ih _ (.loan hx ht rfl) Y w
              (.transparentLoan hl hx ht rfl)
              (hx.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
            exact ⟨m', .head (.loan hx ht rfl) hm', hin⟩
        | mutLoan ℓ τ =>
            obtain ⟨p, hp⟩ := hσl _ _ _ ℓ hl hx rfl
            cases hsep.locUnique _ _ _ (.loan hx rfl hp) hl
            obtain ⟨ρ_b, v_b, hb, hlink⟩ := henv.exclusiveLoanLinked _ _ ℓ hx rfl
            cases hlink with
            | mutLoan h1 h2 _ =>
                cases h1
                subst h2
                obtain ⟨m', hm', hin⟩ := ih _ (.mutLoan hx hb rfl) Y _ (.mutBorrow hb hp rfl)
                  (hb.append (.mutBorrow rfl rfl (.base rfl rfl)))
                exact ⟨m', .head (.mutLoan hx hb rfl) hm', hin⟩
            | cyclicMutLoan h1 | resLoan h1 | cyclicResLoan h1 => cases h1
        | cyclicMutLoan ℓ τ =>
            obtain ⟨p, hp⟩ := hσl _ _ _ ℓ hl hx rfl
            cases hsep.locUnique _ _ _ (.loan hx rfl hp) hl
            obtain ⟨ρ_b, v_b, hb, hlink⟩ := henv.exclusiveLoanLinked _ _ ℓ hx rfl
            cases hlink with
            | cyclicMutLoan h1 h2 _ =>
                cases h1
                subst h2
                obtain ⟨m', hm', hin⟩ := ih _ (.cyclicMutLoan hx hb rfl) Y _
                  (.cyclicMutBorrow hb hp rfl)
                  (hb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
                exact ⟨m', .head (.cyclicMutLoan hx hb rfl) hm', hin⟩
            | mutLoan h1 | resLoan h1 | cyclicResLoan h1 => cases h1

/-! ## Anonymous pushes and heap updates -/

theorem EnvRead.pushAnon_zero {w x : LLBC.Value} {X : LLBC.PathElems} :
    LLBC.EnvRead (Ω.pushAnon w) ⟨0, X⟩ x ↔ LLBC.Read w X x := by
  constructor
  · intro h
    cases h with
    | base hl hr =>
        have hl' : (Ω.pushAnon w).lookup 0 = _ := hl
        rw [LLBC.Env.pushAnon, lookup_cons_zero] at hl'
        cases hl'
        exact hr
  · intro h
    exact .base (by rw [LLBC.Env.pushAnon, lookup_cons_zero]) h

theorem EnvRead.pushAnon_succ {w x : LLBC.Value} {i : Nat} {X : LLBC.PathElems} :
    LLBC.EnvRead (Ω.pushAnon w) ⟨i + 1, X⟩ x ↔ LLBC.EnvRead Ω ⟨i, X⟩ x := by
  constructor
  · intro h
    cases h with
    | base hl hr =>
        have hl' : (Ω.pushAnon w).lookup (i + 1) = _ := hl
        rw [LLBC.Env.pushAnon, lookup_cons_succ] at hl'
        exact .base hl' hr
  · intro h
    cases h with
    | base hl hr =>
        exact .base (by rw [LLBC.Env.pushAnon, lookup_cons_succ]; exact hl) hr

theorem HeapRead.update_ne {H : Heap} {id_block : BlockId} {blk : Block} {π : Path}
    {v : Value} (hne : π.id_block ≠ id_block) :
    HeapRead (H.update id_block blk) π v ↔ HeapRead H π v := by
  constructor
  · intro h
    cases h with
    | base hπ hl hr =>
        subst hπ
        rw [Heap.lookup_update_ne _ _ hne] at hl
        exact .base rfl hl hr
  · intro h
    cases h with
    | base hπ hl hr =>
        subst hπ
        exact .base rfl (by rw [Heap.lookup_update_ne _ _ hne]; exact hl) hr

/-- Local conditions survive a root-preserving change of the LLBC value, an
    extension of σ, a change of the environment that keeps the partners of
    exclusive loans and borrows and creates no shared loans, and a change of
    the heap that keeps the pointer targets of the value. -/
theorem LocalOK.transportH {H H' : Heap} {Ω' : LLBC.Env} {σ' : IdSubst}
    {R : LLBC.Value → LLBC.Value → Prop} {π : Path} {v_l : Value} {u₀ u : LLBC.Value}
    (hok : LocalOK D H Ω σ π v_l u₀) (hroot : SkelRoot R u₀ u) (hlay : LayRel D u₀ u)
    (hσ : ∀ ℓ p, σ.loan ℓ = some p → σ'.loan ℓ = some p)
    (hσb : ∀ b i, σ.box b = some i → σ'.box b = some i)
    (hMB : ∀ ℓ τ ρ_b w, u₀ = .mutLoan ℓ τ → LLBC.EnvRead Ω ρ_b (.mutBorrow ℓ w) →
      ∃ ρ_b' w', LLBC.EnvRead Ω' ρ_b' (.mutBorrow ℓ w'))
    (hCMB : ∀ ℓ τ ρ_b τ_b w, u₀ = .cyclicMutLoan ℓ τ →
      LLBC.EnvRead Ω ρ_b (.cyclicMutBorrow ℓ τ_b w) →
      ∃ ρ_b' τ_b' w', LLBC.EnvRead Ω' ρ_b' (.cyclicMutBorrow ℓ τ_b' w'))
    (hRL : ∀ ℓ τ ρ_l w τ_f, u₀ = .resBorrow ℓ τ → LLBC.EnvRead Ω ρ_l (.resLoan ℓ w τ_f) →
      ∃ ρ_l' w' τ_f', LLBC.EnvRead Ω' ρ_l' (.resLoan ℓ w' τ_f'))
    (hCRL : ∀ ℓ τ ρ_l τ_f w, u₀ = .cyclicResBorrow ℓ τ →
      LLBC.EnvRead Ω ρ_l (.cyclicResLoan ℓ τ_f w) →
      ∃ ρ_l' τ_f' w', LLBC.EnvRead Ω' ρ_l' (.cyclicResLoan ℓ τ_f' w'))
    (hSL : ∀ ℓ τ ρ_l w, u₀ = .shrBorrow ℓ τ → LLBC.EnvRead Ω' ρ_l (.shrLoan ℓ w) →
      ∃ ρ w₀, LLBC.EnvRead Ω ρ (.shrLoan ℓ w₀))
    (hHMB : ∀ ℓ w π' v', u₀ = .mutBorrow ℓ w → σ.loan ℓ = some π' → HeapRead H π' v' →
      HeapRead H' π' v')
    (hHSB : ∀ ℓ τ π' v' ρ_l w, u₀ = .shrBorrow ℓ τ → σ.loan ℓ = some π' →
      LLBC.EnvRead Ω' ρ_l (.shrLoan ℓ w) → HeapRead H π' v' → HeapRead H' π' v')
    (hHRB : ∀ ℓ τ π' v', u₀ = .resBorrow ℓ τ → σ.loan ℓ = some π' → HeapRead H π' v' →
      HeapRead H' π' v')
    (hHCRB : ∀ ℓ τ π' v', u₀ = .cyclicResBorrow ℓ τ → σ.loan ℓ = some π' →
      HeapRead H π' v' → HeapRead H' π' v')
    (hHBox : ∀ b w i v', u₀ = .box b w → σ.box b = some i → HeapRead H ⟨i, []⟩ v' →
      HeapRead H' ⟨i, []⟩ v') :
    LocalOK D H' Ω' σ' π v_l u := by
  obtain ⟨hlc, hshape⟩ := hok
  refine ⟨hlc.layRel hlay, ?_⟩
  cases hroot with
  | refl hv =>
      subst hv
      cases u with
      | lit | bot | cyclicMutBorrow | fnPtr => exact hshape
      | tuple vs => exact hshape
      | adt => exact hshape
      | shrLoan ℓ w => exact hσ _ _ hshape
      | resLoan ℓ w τ => exact hσ _ _ hshape
      | cyclicResLoan ℓ τ w => exact hσ _ _ hshape
      | mutLoan ℓ τ =>
          obtain ⟨hs, ρ_b, w, hb⟩ := hshape
          exact ⟨hσ _ _ hs, hMB ℓ τ ρ_b w rfl hb⟩
      | cyclicMutLoan ℓ τ =>
          obtain ⟨hs, ρ_b, τ_b, w, hb⟩ := hshape
          exact ⟨hσ _ _ hs, hCMB ℓ τ ρ_b τ_b w rfl hb⟩
      | mutBorrow ℓ w =>
          obtain ⟨π', τ, v', hvl, hs, hread⟩ := hshape
          exact ⟨π', τ, v', hvl, hσ _ _ hs, hHMB ℓ w π' v' rfl hs hread⟩
      | box b w =>
          obtain ⟨i, τ, v', hvl, hs, hread⟩ := hshape
          exact ⟨i, τ, v', hvl, hσb _ _ hs, hHBox b w i v' rfl hs hread⟩
      | shrBorrow ℓ τ_r =>
          obtain ⟨π', τ, hvl, hs, htgt⟩ := hshape
          refine ⟨π', τ, hvl, hσ _ _ hs, fun ρ_l w hsl => ?_⟩
          obtain ⟨ρ, w₀, hsl₀⟩ := hSL ℓ τ_r ρ_l w rfl hsl
          obtain ⟨v', hread, hcomp⟩ := htgt ρ w₀ hsl₀
          exact ⟨v', hHSB ℓ τ_r π' v' ρ_l w rfl hs hsl hread, hcomp⟩
      | resBorrow ℓ τ_r =>
          obtain ⟨π', τ, v', hvl, hs, hread, hcomp, ρ_l, w, τ_f, hrl⟩ := hshape
          obtain ⟨ρ_l', w', τ_f', hrl'⟩ := hRL ℓ τ_r ρ_l w τ_f rfl hrl
          exact ⟨π', τ, v', hvl, hσ _ _ hs, hHRB ℓ τ_r π' v' rfl hs hread, hcomp, ρ_l', w', τ_f',
            hrl'⟩
      | cyclicResBorrow ℓ τ_r =>
          obtain ⟨π', τ, v', hvl, hs, hread, hcomp, ρ_l, τ_f, w, hrl⟩ := hshape
          obtain ⟨ρ_l', τ_f', w', hrl'⟩ := hCRL ℓ τ_r ρ_l τ_f w rfl hrl
          exact ⟨π', τ, v', hvl, hσ _ _ hs, hHCRB ℓ τ_r π' v' rfl hs hread, hcomp, ρ_l', τ_f', w',
            hrl'⟩
  | tuple hv hv' hlen =>
      subst hv hv'
      obtain ⟨vs_l, hvl, hlen'⟩ := hshape
      exact ⟨vs_l, hvl, hlen'.trans hlen⟩
  | adt hv hv' hlen =>
      subst hv hv'
      obtain ⟨vs_l, hvl, hlen'⟩ := hshape
      exact ⟨vs_l, hvl, hlen'.trans hlen⟩
  | mutBorrow hv hv' =>
      subst hv hv'
      obtain ⟨π', τ, v', hvl, hs, hread⟩ := hshape
      exact ⟨π', τ, v', hvl, hσ _ _ hs, hHMB _ _ π' v' rfl hs hread⟩
  | cyclicMutBorrow hv hv' =>
      subst hv hv'
      exact hshape
  | shrLoan hv hv' =>
      subst hv hv'
      exact hσ _ _ hshape
  | resLoan hv hv' =>
      subst hv hv'
      exact hσ _ _ hshape
  | cyclicResLoan hv hv' =>
      subst hv hv'
      exact hσ _ _ hshape
  | box hv hv' =>
      subst hv hv'
      obtain ⟨i, τ, v', hvl, hs, hread⟩ := hshape
      exact ⟨i, τ, v', hvl, hσb _ _ hs, hHBox _ _ i v' rfl hs hread⟩

end BorrowCheck.PL.Sim

end
