module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Reloc

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Normalising the identifier substitution

`SimInv` constrains σ only on the identifiers that `Rel` reaches. Restricting σ
to those identifiers preserves `Separated` and `EnvRel`, and afterwards every
`Loc` is at a reached location or at a loan whose identifier is reached. -/

/-- `v` is a mutable, shared, reserved or cyclic reserved borrow of `ℓ`. -/
def borrowOf : LLBC.Value → Option LLBC.LoanId
  | .mutBorrow ℓ _ | .shrBorrow ℓ _ | .resBorrow ℓ _ | .cyclicResBorrow ℓ _ => some ℓ
  | _ => none

/-- The LLBC locations reached by `Rel` from the named roots. -/
inductive Reach (Ω : LLBC.Env) : LLBC.Path → Prop where
  | root : ∀ {ρ : LLBC.Path} {i : Nat} {x : String} {v : LLBC.Value},
      Ω.elems[i]? = some (LLBC.EnvElem.binding (.named x) v) → ρ = ⟨i, []⟩ → Reach Ω ρ
  | child : ∀ {ρ ρ' : LLBC.Path} {v w : LLBC.Value} {e : LLBC.PathElem},
      Reach Ω ρ → LLBC.EnvRead Ω ρ v → LLBC.Read v [e] w → e ≠ .cycle →
      ρ' = ρ ++ [e] → Reach Ω ρ'
  | mutLoan : ∀ {ρ ρ_b ρ' : LLBC.Path} {ℓ : LLBC.LoanId} {τ : BC.Value} {w : LLBC.Value},
      Reach Ω ρ → LLBC.EnvRead Ω ρ (.mutLoan ℓ τ) → LLBC.EnvRead Ω ρ_b (.mutBorrow ℓ w) →
      ρ' = ρ_b ++ [LLBC.PathElem.deref] → Reach Ω ρ'
  | cyclicMutLoan : ∀ {ρ ρ_b ρ' : LLBC.Path} {ℓ : LLBC.LoanId} {τ τ_b : BC.Value}
      {w : LLBC.Value},
      Reach Ω ρ → LLBC.EnvRead Ω ρ (.cyclicMutLoan ℓ τ) →
      LLBC.EnvRead Ω ρ_b (.cyclicMutBorrow ℓ τ_b w) →
      ρ' = ρ_b ++ [LLBC.PathElem.cycle] → Reach Ω ρ'
  | shrBorrow : ∀ {ρ ρ_l ρ' : LLBC.Path} {ℓ : LLBC.LoanId} {τ : BC.Value} {w : LLBC.Value},
      Reach Ω ρ → LLBC.EnvRead Ω ρ (.shrBorrow ℓ τ) → LLBC.EnvRead Ω ρ_l (.shrLoan ℓ w) →
      ρ' = ρ_l ++ [LLBC.PathElem.loan] → Reach Ω ρ'
  | resBorrow : ∀ {ρ ρ_l ρ' : LLBC.Path} {ℓ : LLBC.LoanId} {τ τ_f : BC.Value}
      {w : LLBC.Value},
      Reach Ω ρ → LLBC.EnvRead Ω ρ (.resBorrow ℓ τ) → LLBC.EnvRead Ω ρ_l (.resLoan ℓ w τ_f) →
      ρ' = ρ_l ++ [LLBC.PathElem.loan] → Reach Ω ρ'
  | cyclicResBorrow : ∀ {ρ ρ_l ρ' : LLBC.Path} {ℓ : LLBC.LoanId} {τ τ_f : BC.Value}
      {w : LLBC.Value},
      Reach Ω ρ → LLBC.EnvRead Ω ρ (.cyclicResBorrow ℓ τ) →
      LLBC.EnvRead Ω ρ_l (.cyclicResLoan ℓ τ_f w) →
      ρ' = ρ_l ++ [LLBC.PathElem.loan] → Reach Ω ρ'

/-- A loan identifier whose loan or borrow is reached. -/
def Used (Ω : LLBC.Env) (ℓ : LLBC.LoanId) : Prop :=
  ∃ ρ v, Reach Ω ρ ∧ LLBC.EnvRead Ω ρ v ∧ (loan v = some ℓ ∨ borrowOf v = some ℓ)

/-- A box identifier whose box is reached. -/
def UsedBox (Ω : LLBC.Env) (b : LLBC.BoxId) : Prop :=
  ∃ ρ w, Reach Ω ρ ∧ LLBC.EnvRead Ω ρ (.box b w)

/-- σ restricted to the identifiers reached by `Rel`. -/
noncomputable def normσ (Ω : LLBC.Env) (σ : IdSubst) : IdSubst where
  box b := open Classical in if UsedBox Ω b then σ.box b else none
  loan ℓ := open Classical in if Used Ω ℓ then σ.loan ℓ else none
  box_inj b b' id_block h h' := by
    by_cases hb : UsedBox Ω b
    · by_cases hb' : UsedBox Ω b'
      · simp only [hb, hb', if_true] at h h'
        exact σ.box_inj b b' id_block h h'
      · simp [hb'] at h'
    · simp [hb] at h

variable {Ω : LLBC.Env} {σ : IdSubst}

theorem normσ_loan_some {ℓ : LLBC.LoanId} {π : Path} (h : (normσ Ω σ).loan ℓ = some π) :
    Used Ω ℓ ∧ σ.loan ℓ = some π := by
  unfold normσ at h
  by_cases hu : Used Ω ℓ
  · simp only [hu, if_true] at h
    exact ⟨hu, h⟩
  · simp [hu] at h

theorem normσ_box_some {b : LLBC.BoxId} {id_block : BlockId}
    (h : (normσ Ω σ).box b = some id_block) : UsedBox Ω b ∧ σ.box b = some id_block := by
  unfold normσ at h
  by_cases hu : UsedBox Ω b
  · simp only [hu, if_true] at h
    exact ⟨hu, h⟩
  · simp [hu] at h

theorem normσ_loan_of_used {ℓ : LLBC.LoanId} (hu : Used Ω ℓ) :
    (normσ Ω σ).loan ℓ = σ.loan ℓ := by
  simp [normσ, hu]

theorem normσ_box_of_used {b : LLBC.BoxId} (hu : UsedBox Ω b) :
    (normσ Ω σ).box b = σ.box b := by
  simp [normσ, hu]

/-! ## Restriction preserves storage separation -/

theorem Loc.of_normσ {Ω_l : Env} {ρ : LLBC.Path} {π : Path}
    (h : Loc Ω_l Ω (Sim.normσ Ω σ) ρ π) : Loc Ω_l Ω σ ρ π := by
  induction h with
  | binder hm hρ hπ => exact .binder hm hρ hπ
  | loan hread hloan hσ => exact .loan hread hloan (normσ_loan_some hσ).2
  | mutBorrow hread hσ hρ => exact .mutBorrow hread (normσ_loan_some hσ).2 hρ
  | cyclicMutBorrow hread hσ hρ => exact .cyclicMutBorrow hread (normσ_loan_some hσ).2 hρ
  | box hread hσ hρ hπ => exact .box hread (normσ_box_some hσ).2 hρ hπ
  | field _ hread hf hρ hπ ih => exact .field ih hread hf hρ hπ
  | transparentLoan _ hread ht hρ ih => exact .transparentLoan ih hread ht hρ

theorem Separated.normσ {Ω_l : Env} (h : Separated Ω_l Ω σ) : Separated Ω_l Ω (Sim.normσ Ω σ) where
  locUnique ρ π π' hl hl' := h.locUnique ρ π π' hl.of_normσ hl'.of_normσ
  inPlace ρ ρ' π Pi v v' hl hl' hr hr' hc hc' :=
    h.inPlace ρ ρ' π Pi v v' hl.of_normσ hl'.of_normσ hr hr' hc hc'
  boxFresh b id_block x hb := h.boxFresh b id_block x (normσ_box_some hb).2
  blocksDistinct := h.blocksDistinct

/-! ## Restriction preserves the relation -/

theorem Reach.step {ρ : LLBC.Path} {X w : LLBC.Value} {e : LLBC.PathElem}
    (hreach : Reach Ω ρ) (hread : LLBC.EnvRead Ω ρ X) (hstep : LLBC.Read X [e] w)
    (he : e ≠ .cycle) : LLBC.EnvRead Ω (ρ ++ [e]) w ∧ Reach Ω (ρ ++ [e]) :=
  ⟨hread.append hstep, .child hreach hread hstep he rfl⟩

variable {D : BC.DeclCtx} {H : Heap}

theorem Rel.normσ {n : Nat} {π : Path} {v_l : Value} {X : LLBC.Value}
    (h : Rel D H Ω σ n π v_l X) :
    ∀ ρ, LLBC.EnvRead Ω ρ X → Reach Ω ρ → Rel D H Ω (Sim.normσ Ω σ) n π v_l X := by
  induction h using Rel.rec
    (motive_2 := fun n π' τ X (_ : ShrBorrowTarget D H Ω σ n π' τ X) =>
      ∀ ρ, LLBC.EnvRead Ω ρ X → Reach Ω ρ → ShrBorrowTarget D H Ω (Sim.normσ Ω σ) n π' τ X) with
  | zero hm =>
      intro _ _ _
      exact .zero hm
  | literal hm hl hr hc =>
      intro _ _ _
      exact .literal hm hl hr hc
  | fnPtr hm hl hr hc =>
      intro _ _ _
      exact .fnPtr hm hl hr hc
  | tuple hm hl hr hlen _ hc ih =>
      intro ρ hread hreach
      subst hr
      refine .tuple hm hl rfl hlen (fun i hi => ?_) hc
      have hi' : i < _ := hlen ▸ hi
      have hstep : LLBC.Read (.tuple _) [LLBC.PathElem.field i] _ :=
        .fieldTuple rfl (List.getElem?_eq_getElem hi') rfl (.base rfl rfl)
      exact ih i hi _ (hread.append hstep) (.child hreach hread hstep (by simp) rfl)
  | @adt m n π w_l w_r T c τs vs_l vs_r hm hl hr hlen _ hc ih =>
      intro ρ hread hreach
      subst hr
      refine .adt hm hl rfl hlen (fun i hi => ?_) hc
      have hi' : i < vs_r.length := hlen ▸ hi
      have hstep : LLBC.Read (.adt T c τs vs_r) [LLBC.PathElem.field i] vs_r[i] :=
        .fieldAdt rfl (List.getElem?_eq_getElem hi') rfl (.base rfl rfl)
      exact ih i hi _ (hread.append hstep) (.child hreach hread hstep (by simp) rfl)
  | bottom hm hr hcompat hc =>
      intro _ _ _
      exact .bottom hm hr hcompat hc
  | shrLoan hm hr hσ _ hc ih =>
      intro ρ hread hreach
      subst hr
      have hu : Used Ω _ := ⟨ρ, _, hreach, hread, Or.inl rfl⟩
      have hs := Reach.step hreach hread (.shrLoan rfl rfl (.base rfl rfl)) (by simp)
      exact .shrLoan hm rfl (by rw [normσ_loan_of_used hu]; exact hσ)
        (ih _ hs.1 hs.2) hc
  | mutLoan hm hr hσ hborrow _ hc ih =>
      intro ρ hread hreach
      subst hr
      have hu : Used Ω _ := ⟨ρ, _, hreach, hread, Or.inl rfl⟩
      exact .mutLoan hm rfl (by rw [normσ_loan_of_used hu]; exact hσ) hborrow
        (ih _ (hborrow.append (.mutBorrow rfl rfl (.base rfl rfl)))
          (.mutLoan hreach hread hborrow rfl)) hc
  | mutBorrow hm hl hr hσ hheap _ hc ih =>
      intro ρ hread hreach
      subst hr
      have hu : Used Ω _ := ⟨ρ, _, hreach, hread, Or.inr rfl⟩
      have hs := Reach.step hreach hread (.mutBorrow rfl rfl (.base rfl rfl)) (by simp)
      exact .mutBorrow hm hl rfl (by rw [normσ_loan_of_used hu]; exact hσ) hheap
        (ih _ hs.1 hs.2) hc
  | shrBorrow hm hl hr hσ _ hc ih =>
      intro ρ hread hreach
      subst hr
      have hu : Used Ω _ := ⟨ρ, _, hreach, hread, Or.inr rfl⟩
      refine .shrBorrow hm hl rfl (by rw [normσ_loan_of_used hu]; exact hσ) ?_ hc
      intro ρ_l v_r hl'
      exact ih ρ_l v_r hl' _ (hl'.append (.shrLoan rfl rfl (.base rfl rfl)))
        (.shrBorrow hreach hread hl' rfl)
  | resLoan hm hr hσ _ hc ih =>
      intro ρ hread hreach
      subst hr
      have hu : Used Ω _ := ⟨ρ, _, hreach, hread, Or.inl rfl⟩
      have hs := Reach.step hreach hread (.resLoan rfl rfl (.base rfl rfl)) (by simp)
      exact .resLoan hm rfl (by rw [normσ_loan_of_used hu]; exact hσ)
        (ih _ hs.1 hs.2) hc
  | resBorrow hm hl hr hσ hloan hheap hcompat _ hc ih =>
      intro ρ hread hreach
      subst hr
      have hu : Used Ω _ := ⟨ρ, _, hreach, hread, Or.inr rfl⟩
      exact .resBorrow hm hl rfl (by rw [normσ_loan_of_used hu]; exact hσ) hloan hheap hcompat
        (ih _ (hloan.append (.resLoan rfl rfl (.base rfl rfl)))
          (.resBorrow hreach hread hloan rfl)) hc
  | cyclicMutLoan hm hr hσ hborrow _ hc ih =>
      intro ρ hread hreach
      subst hr
      have hu : Used Ω _ := ⟨ρ, _, hreach, hread, Or.inl rfl⟩
      exact .cyclicMutLoan hm rfl (by rw [normσ_loan_of_used hu]; exact hσ) hborrow
        (ih _ (hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
          (.cyclicMutLoan hreach hread hborrow rfl)) hc
  | cyclicMutBorrow hm hr hcompat hc =>
      intro _ _ _
      exact .cyclicMutBorrow hm hr hcompat hc
  | cyclicResLoan hm hr hσ _ hc ih =>
      intro ρ hread hreach
      subst hr
      have hu : Used Ω _ := ⟨ρ, _, hreach, hread, Or.inl rfl⟩
      have hs := Reach.step hreach hread (.cyclicResLoan rfl rfl (.base rfl rfl)) (by simp)
      exact .cyclicResLoan hm rfl (by rw [normσ_loan_of_used hu]; exact hσ)
        (ih _ hs.1 hs.2) hc
  | cyclicResBorrow hm hl hr hσ hloan hheap hcompat _ hc ih =>
      intro ρ hread hreach
      subst hr
      have hu : Used Ω _ := ⟨ρ, _, hreach, hread, Or.inr rfl⟩
      exact .cyclicResBorrow hm hl rfl (by rw [normσ_loan_of_used hu]; exact hσ) hloan hheap
        hcompat (ih _ (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
          (.cyclicResBorrow hreach hread hloan rfl)) hc
  | box hm hl hr hσ hheap _ hc ih =>
      intro ρ hread hreach
      subst hr
      have hu : UsedBox Ω _ := ⟨ρ, _, hreach, hread⟩
      have hs := Reach.step hreach hread (.derefBox rfl rfl (.base rfl rfl)) (by simp)
      exact .box hm hl rfl (by rw [normσ_box_of_used hu]; exact hσ) hheap
        (ih _ hs.1 hs.2) hc
  | intro hheap hcompat _ ih ρ hread hreach =>
      exact .intro hheap hcompat (ih ρ hread hreach)

theorem EnvRel.normσ {m : Nat} {Ω_l : Env} {Ω_r : LLBC.Env}
    (h : EnvRel D H Ω σ m Ω_l Ω_r) :
    ∀ pre : List LLBC.EnvElem, Ω.elems = pre ++ Ω_r.elems →
      EnvRel D H Ω (Sim.normσ Ω σ) m Ω_l Ω_r := by
  induction h with
  | envZero hm =>
      intro _ _
      exact .envZero hm
  | empty hm hl hr =>
      intro _ _
      exact .empty hm hl hr
  | frame hm hl hr _ ih =>
      intro pre hpre
      subst hr
      refine .frame hm hl rfl (ih (pre ++ [.frame]) ?_)
      rw [hpre]
      simp [LLBC.Env.pushFrame]
  | @binder m n Ω_l Ω'_l Ω_r Ω'_r x id_block v_l v_r hm hl hr hheap hrel _ ih =>
      intro pre hpre
      subst hr
      have hget : Ω.elems[pre.length]? = some (.binding (.named x) v_r) := by
        rw [hpre]
        simp [LLBC.Env.cons]
      have hread : LLBC.EnvRead Ω ⟨pre.length, []⟩ v_r :=
        .base (by simp [LLBC.Env.lookup, hget]) (.base rfl rfl)
      refine .binder hm hl rfl hheap (hrel.normσ _ hread (.root hget rfl))
        (ih (pre ++ [.binding (.named x) v_r]) ?_)
      rw [hpre]
      simp [LLBC.Env.cons]
  | @anon m n Ω_l Ω_r Ω'_r v_r hm hr _ ih =>
      intro pre hpre
      subst hr
      refine .anon hm rfl (ih (pre ++ [.binding .anon v_r]) ?_)
      rw [hpre]
      simp [LLBC.Env.cons]

/-! ## Depth monotonicity and further inversions -/

theorem Rel.mono {m : Nat} {π : Path} {v_l : Value} {X : LLBC.Value}
    (h : Rel D H Ω σ m π v_l X) : ∀ k, k ≤ m → Rel D H Ω σ k π v_l X := by
  induction h using Rel.rec
    (motive_2 := fun m π' τ X (_ : ShrBorrowTarget D H Ω σ m π' τ X) =>
      ∀ k, k ≤ m → ShrBorrowTarget D H Ω σ k π' τ X) with
  | zero hm =>
      intro k hk
      exact .zero (by omega)
  | literal hm hl hr hc =>
      intro k hk
      cases k with
      | zero => exact .zero rfl
      | succ k => exact .literal rfl hl hr hc
  | fnPtr hm hl hr hc =>
      intro k hk
      cases k with
      | zero => exact .zero rfl
      | succ k => exact .fnPtr rfl hl hr hc
  | tuple hm hl hr hlen _ hc ih =>
      intro k hk
      cases k with
      | zero => exact .zero rfl
      | succ k => exact .tuple rfl hl hr hlen (fun i hi => ih i hi (k + 1) (by omega)) hc
  | adt hm hl hr hlen _ hc ih =>
      intro k hk
      cases k with
      | zero => exact .zero rfl
      | succ k => exact .adt rfl hl hr hlen (fun i hi => ih i hi (k + 1) (by omega)) hc
  | bottom hm hr hcompat hc =>
      intro k hk
      cases k with
      | zero => exact .zero rfl
      | succ k => exact .bottom rfl hr hcompat hc
  | shrLoan hm hr hσ _ hc ih =>
      intro k hk
      cases k with
      | zero => exact .zero rfl
      | succ k => exact .shrLoan rfl hr hσ (ih (k + 1) (by omega)) hc
  | mutLoan hm hr hσ hborrow _ hc ih =>
      intro k hk
      cases k with
      | zero => exact .zero rfl
      | succ k => exact .mutLoan rfl hr hσ hborrow (ih (k + 1) (by omega)) hc
  | mutBorrow hm hl hr hσ hheap _ hc ih =>
      intro k hk
      cases k with
      | zero => exact .zero rfl
      | succ k => exact .mutBorrow rfl hl hr hσ hheap (ih k (by omega)) hc
  | shrBorrow hm hl hr hσ _ hc ih =>
      intro k hk
      cases k with
      | zero => exact .zero rfl
      | succ k => exact .shrBorrow rfl hl hr hσ (fun ρ_l v_r h => ih ρ_l v_r h k (by omega)) hc
  | resLoan hm hr hσ _ hc ih =>
      intro k hk
      cases k with
      | zero => exact .zero rfl
      | succ k => exact .resLoan rfl hr hσ (ih (k + 1) (by omega)) hc
  | resBorrow hm hl hr hσ hloan hheap hcompat _ hc ih =>
      intro k hk
      cases k with
      | zero => exact .zero rfl
      | succ k => exact .resBorrow rfl hl hr hσ hloan hheap hcompat (ih k (by omega)) hc
  | cyclicMutLoan hm hr hσ hborrow _ hc ih =>
      intro k hk
      cases k with
      | zero => exact .zero rfl
      | succ k => exact .cyclicMutLoan rfl hr hσ hborrow (ih k (by omega)) hc
  | cyclicMutBorrow hm hr hcompat hc =>
      intro k hk
      cases k with
      | zero => exact .zero rfl
      | succ k => exact .cyclicMutBorrow rfl hr hcompat hc
  | cyclicResLoan hm hr hσ _ hc ih =>
      intro k hk
      cases k with
      | zero => exact .zero rfl
      | succ k => exact .cyclicResLoan rfl hr hσ (ih (k + 1) (by omega)) hc
  | cyclicResBorrow hm hl hr hσ hloan hheap hcompat _ hc ih =>
      intro k hk
      cases k with
      | zero => exact .zero rfl
      | succ k => exact .cyclicResBorrow rfl hl hr hσ hloan hheap hcompat (ih k (by omega)) hc
  | box hm hl hr hσ hheap _ hc ih =>
      intro k hk
      cases k with
      | zero => exact .zero rfl
      | succ k => exact .box rfl hl hr hσ hheap (ih k (by omega)) hc
  | intro hheap hcompat _ ih k hk =>
      exact .intro hheap hcompat (ih k hk)

theorem Rel.mutLoan_inv {n : Nat} {π : Path} {v_l : Value} {ℓ : LLBC.LoanId} {τ : BC.Value}
    (h : Rel D H Ω σ (n + 1) π v_l (.mutLoan ℓ τ)) :
    σ.loan ℓ = some π ∧ ∃ ρ_b v_r, LLBC.EnvRead Ω ρ_b (.mutBorrow ℓ v_r) ∧
      Rel D H Ω σ (n + 1) π v_l v_r := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | mutLoan hm hr hσ hborrow hrel _ =>
      cases hr
      cases Nat.succ.inj hm
      exact ⟨hσ, _, _, hborrow, hrel⟩
  | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrBorrow _ _ hr
  | shrLoan _ hr | mutBorrow _ _ hr | resLoan _ hr | cyclicMutLoan _ hr
  | cyclicMutBorrow _ hr | cyclicResLoan _ hr | box _ _ hr | resBorrow _ _ hr
  | cyclicResBorrow _ _ hr =>
      cases hr

theorem Rel.cyclicResLoan_inv {n : Nat} {π : Path} {v_l : Value} {ℓ : LLBC.LoanId}
    {τ : BC.Value} {v_r : LLBC.Value} (h : Rel D H Ω σ (n + 1) π v_l (.cyclicResLoan ℓ τ v_r)) :
    σ.loan ℓ = some π ∧ Rel D H Ω σ (n + 1) π v_l v_r := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | cyclicResLoan hm hr hσ hrel _ =>
      cases hr
      cases Nat.succ.inj hm
      exact ⟨hσ, hrel⟩
  | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrBorrow _ _ hr
  | shrLoan _ hr | mutBorrow _ _ hr | resLoan _ hr | cyclicMutLoan _ hr
  | cyclicMutBorrow _ hr | mutLoan _ hr | box _ _ hr | resBorrow _ _ hr
  | cyclicResBorrow _ _ hr =>
      cases hr

theorem Rel.resBorrow_inv {n : Nat} {π : Path} {v_l : Value} {ℓ : LLBC.LoanId}
    {τ_r : BC.Value} (h : Rel D H Ω σ (n + 1) π v_l (.resBorrow ℓ τ_r)) :
    ∃ π' v_t v_r ρ_l τ_f, σ.loan ℓ = some π' ∧ LLBC.EnvRead Ω ρ_l (.resLoan ℓ v_r τ_f) ∧
      Rel D H Ω σ n π' v_t v_r := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | resBorrow hm _ hr hσ hloan _ _ hrel _ =>
      cases hr
      cases Nat.succ.inj hm
      exact ⟨_, _, _, _, _, hσ, hloan, hrel⟩
  | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrBorrow _ _ hr
  | shrLoan _ hr | mutBorrow _ _ hr | resLoan _ hr | cyclicMutLoan _ hr
  | cyclicMutBorrow _ hr | mutLoan _ hr | box _ _ hr | cyclicResLoan _ hr
  | cyclicResBorrow _ _ hr =>
      cases hr

/-- A related loan or borrow (other than a cyclic mutable borrow) has σ defined. -/
theorem Rel.loan_defined {n : Nat} {π : Path} {v_l : Value} {X : LLBC.Value} {ℓ : LLBC.LoanId}
    (h : Rel D H Ω σ (n + 1) π v_l X) (hX : loan X = some ℓ ∨ borrowOf X = some ℓ) :
    ∃ p, σ.loan ℓ = some p := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | cyclicMutBorrow _ hr
  | box _ _ hr =>
      subst hr
      simp [loan, borrowOf] at hX
  | shrLoan _ hr hσ | mutLoan _ hr hσ | resLoan _ hr hσ | cyclicMutLoan _ hr hσ
  | cyclicResLoan _ hr hσ | mutBorrow _ _ hr hσ | shrBorrow _ _ hr hσ | resBorrow _ _ hr hσ
  | cyclicResBorrow _ _ hr hσ =>
      subst hr
      simp only [loan, borrowOf, Option.some.injEq, reduceCtorEq, or_false, false_or] at hX
      subst hX
      exact ⟨_, hσ⟩

/-! ## Reached locations are related -/

theorem Rel.step_all {v w : LLBC.Value} {e : LLBC.PathElem}
    (hall : ∀ n, ∃ π v_l, Rel D H Ω σ (n + 1) π v_l v) (hstep : LLBC.Read v [e] w)
    (he : e ≠ .cycle) : ∀ n, ∃ π v_l, Rel D H Ω σ (n + 1) π v_l w := by
  intro n
  cases hstep with
  | base hPi _ => cases hPi
  | derefBox hv hPi hQ =>
      subst hv
      cases hPi
      cases read_nil_inv hQ
      obtain ⟨_, _, h⟩ := hall (n + 1)
      obtain ⟨_, _, _, _, _, _, hrel⟩ := h.box_inv
      exact ⟨_, _, hrel⟩
  | mutBorrow hv hPi hQ =>
      subst hv
      cases hPi
      cases read_nil_inv hQ
      obtain ⟨_, _, h⟩ := hall (n + 1)
      obtain ⟨_, _, _, _, _, _, hrel⟩ := h.mutBorrow_inv
      exact ⟨_, _, hrel⟩
  | shrLoan hv hPi hQ =>
      subst hv
      cases hPi
      cases read_nil_inv hQ
      obtain ⟨_, _, h⟩ := hall n
      exact ⟨_, _, h.shrLoan_inv.2⟩
  | cyclicMutBorrow hv hPi _ =>
      subst hv
      cases hPi
      exact absurd rfl he
  | resLoan hv hPi hQ =>
      subst hv
      cases hPi
      cases read_nil_inv hQ
      obtain ⟨_, _, h⟩ := hall n
      exact ⟨_, _, h.resLoan_inv.2⟩
  | cyclicResLoan hv hPi hQ =>
      subst hv
      cases hPi
      cases read_nil_inv hQ
      obtain ⟨_, _, h⟩ := hall n
      exact ⟨_, _, h.cyclicResLoan_inv.2⟩
  | fieldTuple hv hf hPi hQ =>
      subst hv
      cases hPi
      cases read_nil_inv hQ
      obtain ⟨hi, hvf⟩ := List.getElem?_eq_some_iff.mp hf
      obtain ⟨_, _, h⟩ := hall n
      obtain ⟨vs_l, _, hlen, hrel⟩ := h.tuple_inv
      have := hrel _ (lt_of_lt_of_eq hi hlen.symm)
      rw [hvf] at this
      exact ⟨_, _, this⟩
  | fieldAdt hv hf hPi hQ =>
      subst hv
      cases hPi
      cases read_nil_inv hQ
      obtain ⟨hi, hvf⟩ := List.getElem?_eq_some_iff.mp hf
      obtain ⟨_, _, h⟩ := hall n
      obtain ⟨vs_l, _, hlen, hrel⟩ := h.adt_inv
      have := hrel _ (lt_of_lt_of_eq hi hlen.symm)
      rw [hvf] at this
      exact ⟨_, _, this⟩

theorem envRead_root {i : Nat} {b : LLBC.Binder} {v X : LLBC.Value}
    (hget : Ω.elems[i]? = some (.binding b v)) (h : LLBC.EnvRead Ω ⟨i, []⟩ X) : X = v :=
  LLBC.EnvRead.deterministic h (.base (by simp [LLBC.Env.lookup, hget]) (.base rfl rfl))

theorem Reach.rel (hinv : EnvInv D Ω)
    (hroot : ∀ (i : Nat) (x : String) (v : LLBC.Value),
      Ω.elems[i]? = some (LLBC.EnvElem.binding (.named x) v) →
      ∀ n, ∃ π v_l, Rel D H Ω σ (n + 1) π v_l v)
    {ρ : LLBC.Path} (h : Reach Ω ρ) :
    ∀ X, LLBC.EnvRead Ω ρ X → ∀ n, ∃ π v_l, Rel D H Ω σ (n + 1) π v_l X := by
  induction h with
  | root hget hρ =>
      intro X hX
      subst hρ
      rw [envRead_root hget hX]
      exact hroot _ _ _ hget
  | child _ hread hstep he hρ ih =>
      intro X hX
      subst hρ
      rw [LLBC.EnvRead.deterministic hX (hread.append hstep)]
      exact Rel.step_all (ih _ hread) hstep he
  | mutLoan _ hread hborrow hρ ih =>
      intro X hX n
      subst hρ
      rw [LLBC.EnvRead.deterministic hX (hborrow.append (.mutBorrow rfl rfl (.base rfl rfl)))]
      obtain ⟨_, _, h⟩ := ih _ hread n
      obtain ⟨_, ρ_b, _, hb, hrel⟩ := h.mutLoan_inv
      cases hinv.exclusiveUnique _ _ _ _ _ hborrow hb rfl rfl
      cases LLBC.EnvRead.deterministic hborrow hb
      exact ⟨_, _, hrel⟩
  | cyclicMutLoan _ hread hborrow hρ ih =>
      intro X hX n
      subst hρ
      rw [LLBC.EnvRead.deterministic hX
        (hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))]
      obtain ⟨_, _, h⟩ := ih _ hread (n + 1)
      obtain ⟨ρ_b, _, _, _, hb, hrel⟩ := h.cyclicMutLoan_inv
      cases hinv.exclusiveUnique _ _ _ _ _ hborrow hb rfl rfl
      cases LLBC.EnvRead.deterministic hborrow hb
      exact ⟨_, _, hrel⟩
  | shrBorrow _ hread hl hρ ih =>
      intro X hX n
      subst hρ
      rw [LLBC.EnvRead.deterministic hX (hl.append (.shrLoan rfl rfl (.base rfl rfl)))]
      obtain ⟨_, _, h⟩ := ih _ hread (n + 1)
      obtain ⟨_, _, _, _, htgt⟩ := h.shrBorrow_inv
      obtain ⟨_, _, _, hrel⟩ := (htgt _ _ hl).elim
      exact ⟨_, _, hrel⟩
  | resBorrow _ hread hl hρ ih =>
      intro X hX n
      subst hρ
      rw [LLBC.EnvRead.deterministic hX (hl.append (.resLoan rfl rfl (.base rfl rfl)))]
      obtain ⟨_, _, h⟩ := ih _ hread (n + 1)
      obtain ⟨_, _, _, _, _, _, hl', hrel⟩ := h.resBorrow_inv
      cases hinv.loanUnique _ _ _ _ _ hl hl' rfl rfl
      cases LLBC.EnvRead.deterministic hl hl'
      exact ⟨_, _, hrel⟩
  | cyclicResBorrow _ hread hl hρ ih =>
      intro X hX n
      subst hρ
      rw [LLBC.EnvRead.deterministic hX (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl)))]
      obtain ⟨_, _, h⟩ := ih _ hread (n + 1)
      obtain ⟨_, _, _, _, _, _, _, _, hl', _, _, hrel⟩ := h.cyclicResBorrow_inv
      cases hinv.loanUnique _ _ _ _ _ hl hl' rfl rfl
      cases LLBC.EnvRead.deterministic hl hl'
      exact ⟨_, _, hrel⟩

theorem EnvRel.root {m : Nat} {Ω_l : Env} {Ω_r : LLBC.Env} (h : EnvRel D H Ω σ m Ω_l Ω_r) :
    ∀ pre : List LLBC.EnvElem, Ω.elems = pre ++ Ω_r.elems →
      0 < m → ∀ (i : Nat) (x : String) (v : LLBC.Value), pre.length ≤ i →
        Ω.elems[i]? = some (LLBC.EnvElem.binding (.named x) v) → ∃ π v_l, Rel D H Ω σ m π v_l v := by
  induction h with
  | envZero hm =>
      intro _ _ hpos
      omega
  | empty _ _ hr =>
      intro pre hpre _ i x v hi hget
      subst hr
      rw [hpre, LLBC.Env.empty, List.append_nil, List.getElem?_eq_none hi] at hget
      cases hget
  | frame hm _ hr _ ih =>
      intro pre hpre _ i x v hi hget
      subst hr hm
      by_cases hieq : i = pre.length
      · subst hieq
        rw [hpre] at hget
        simp [LLBC.Env.pushFrame] at hget
      · exact ih (pre ++ [.frame]) (by rw [hpre]; simp [LLBC.Env.pushFrame]) (Nat.succ_pos _) i x v
          (by simp only [List.length_append, List.length_singleton]; omega) hget
  | @binder m n Ω_l Ω'_l Ω_r Ω'_r y id_block v_l v_r hm _ hr _ hrel _ ih =>
      intro pre hpre _ i x v hi hget
      subst hr hm
      by_cases hieq : i = pre.length
      · subst hieq
        rw [hpre] at hget
        simp only [LLBC.Env.cons, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, LLBC.EnvElem.binding.injEq] at hget
        rw [← hget.2]
        exact ⟨_, _, hrel⟩
      · exact ih (pre ++ [.binding (.named y) v_r]) (by rw [hpre]; simp [LLBC.Env.cons]) (Nat.succ_pos _) i x v
          (by simp only [List.length_append, List.length_singleton]; omega) hget
  | @anon m n Ω_l Ω_r Ω'_r v_r hm hr _ ih =>
      intro pre hpre _ i x v hi hget
      subst hr hm
      by_cases hieq : i = pre.length
      · subst hieq
        rw [hpre] at hget
        simp [LLBC.Env.cons] at hget
      · exact ih (pre ++ [.binding .anon v_r]) (by rw [hpre]; simp [LLBC.Env.cons]) (Nat.succ_pos _) i x v
          (by simp only [List.length_append, List.length_singleton]; omega) hget

theorem EnvRel.roots_all {Ω_l : Env} (hrel : ∀ n, EnvRel D H Ω σ n Ω_l Ω) :
    ∀ (i : Nat) (x : String) (v : LLBC.Value),
      Ω.elems[i]? = some (LLBC.EnvElem.binding (.named x) v) →
      ∀ n, ∃ π v_l, Rel D H Ω σ (n + 1) π v_l v :=
  fun i x v hget n => (hrel (n + 1)).root [] rfl (Nat.succ_pos _) i x v (Nat.zero_le _) hget

/-! ## Locations under the restricted σ are reached -/

theorem MatchedBinder.get {x : String} {id_block : BlockId} {Ω_l : Env}
    {elems : List LLBC.EnvElem} {i : Nat} (h : MatchedBinder x id_block Ω_l elems i) :
    ∃ v, elems[i]? = some (.binding (.named x) v) := by
  induction h with
  | here _ hr hi =>
      subst hr hi
      exact ⟨_, rfl⟩
  | frame _ hr _ hi ih =>
      subst hr hi
      exact ih
  | binder _ hr _ hi ih =>
      subst hr hi
      exact ih
  | anon hr _ hi ih =>
      subst hr hi
      exact ih

theorem borrowOf_cases {v : LLBC.Value} {ℓ : LLBC.LoanId} (h : borrowOf v = some ℓ) :
    exclusive v = some ℓ ∨ ∃ τ, v = .shrBorrow ℓ τ := by
  cases v with
  | mutBorrow | resBorrow | cyclicResBorrow => exact .inl h
  | shrBorrow ℓ' τ =>
      cases h
      exact .inr ⟨τ, rfl⟩
  | lit | tuple | mutLoan | cyclicMutLoan | cyclicMutBorrow | resLoan | cyclicResLoan
  | shrLoan | box | adt | bot | fnPtr =>
      cases h

theorem HasField.read {v : LLBC.Value} {i : Nat} (h : HasField v i) :
    ∃ w, LLBC.Read v [LLBC.PathElem.field i] w := by
  rcases h with ⟨vs, hv, hi⟩ | ⟨T, c, τs, vs, hv, hi⟩
  · subst hv
    exact ⟨_, .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)⟩
  · subst hv
    exact ⟨_, .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)⟩

theorem TransparentLoan.read {v : LLBC.Value} (h : TransparentLoan v) :
    ∃ w, LLBC.Read v [LLBC.PathElem.loan] w := by
  rcases h with ⟨ℓ, w, hv⟩ | ⟨ℓ, w, τ, hv⟩ | ⟨ℓ, τ, w, hv⟩
  · subst hv
    exact ⟨_, .shrLoan rfl rfl (.base rfl rfl)⟩
  · subst hv
    exact ⟨_, .resLoan rfl rfl (.base rfl rfl)⟩
  · subst hv
    exact ⟨_, .cyclicResLoan rfl rfl (.base rfl rfl)⟩

theorem Used.mutBorrow (hinv : EnvInv D Ω) {ρ_b : LLBC.Path} {ℓ : LLBC.LoanId} {w : LLBC.Value}
    (hb : LLBC.EnvRead Ω ρ_b (.mutBorrow ℓ w)) (hu : Used Ω ℓ) :
    Reach Ω (ρ_b ++ [LLBC.PathElem.deref]) := by
  obtain ⟨ρ, v, hreach, hread, hv⟩ := hu
  obtain ⟨ρ_l, v_l, hl, hlink⟩ := hinv.exclusiveLinked _ _ ℓ hb rfl
  have hml : ∃ τ, v_l = .mutLoan ℓ τ := by
    cases hlink with
    | mutLoan h1 h2 _ =>
        cases h2
        exact ⟨_, h1⟩
    | cyclicMutLoan _ h2 _ => cases h2
    | resLoan _ h2 _ _ => cases h2
    | cyclicResLoan _ h2 _ _ => cases h2
  obtain ⟨τ, hτ⟩ := hml
  subst hτ
  rcases hv with hv | hv
  · cases hinv.loanUnique _ _ _ _ ℓ hread hl hv rfl
    cases LLBC.EnvRead.deterministic hread hl
    exact .mutLoan hreach hread hb rfl
  · rcases borrowOf_cases hv with hv | ⟨τ', hv⟩
    · cases hinv.exclusiveUnique _ _ _ _ ℓ hread hb hv rfl
      cases LLBC.EnvRead.deterministic hread hb
      exact .child hreach hread (.mutBorrow rfl rfl (.base rfl rfl)) (by simp) rfl
    · subst hv
      obtain ⟨_, h, _⟩ := hinv.shrBorrowLoan _ _ _ _ _ hread hl rfl
      cases h

theorem Used.cyclicMutBorrow (hinv : EnvInv D Ω) {ρ_b : LLBC.Path} {ℓ : LLBC.LoanId}
    {τ_b : BC.Value} {w : LLBC.Value}
    (hb : LLBC.EnvRead Ω ρ_b (.cyclicMutBorrow ℓ τ_b w)) (hu : Used Ω ℓ) :
    Reach Ω (ρ_b ++ [LLBC.PathElem.cycle]) := by
  obtain ⟨ρ, v, hreach, hread, hv⟩ := hu
  obtain ⟨ρ_l, v_l, hl, hlink⟩ := hinv.exclusiveLinked _ _ ℓ hb rfl
  have hml : ∃ τ, v_l = .cyclicMutLoan ℓ τ := by
    cases hlink with
    | mutLoan _ h2 _ => cases h2
    | cyclicMutLoan h1 h2 _ =>
        cases h2
        exact ⟨_, h1⟩
    | resLoan _ h2 _ _ => cases h2
    | cyclicResLoan _ h2 _ _ => cases h2
  obtain ⟨τ, hτ⟩ := hml
  subst hτ
  rcases hv with hv | hv
  · cases hinv.loanUnique _ _ _ _ ℓ hread hl hv rfl
    cases LLBC.EnvRead.deterministic hread hl
    exact .cyclicMutLoan hreach hread hb rfl
  · rcases borrowOf_cases hv with hv' | ⟨τ', hv'⟩
    · cases hinv.exclusiveUnique _ _ _ _ ℓ hread hb hv' rfl
      cases LLBC.EnvRead.deterministic hread hb
      cases hv
    · subst hv'
      obtain ⟨_, h, _⟩ := hinv.shrBorrowLoan _ _ _ _ _ hread hl rfl
      cases h

theorem UsedBox.box (hinv : EnvInv D Ω) {ρ_b : LLBC.Path} {b : LLBC.BoxId} {w : LLBC.Value}
    (hb : LLBC.EnvRead Ω ρ_b (.box b w)) (hu : UsedBox Ω b) :
    Reach Ω (ρ_b ++ [LLBC.PathElem.deref]) := by
  obtain ⟨ρ, w', hreach, hread⟩ := hu
  cases hinv.boxUnique _ _ _ _ _ hread hb
  cases LLBC.EnvRead.deterministic hread hb
  exact .child hreach hread (.derefBox rfl rfl (.base rfl rfl)) (by simp) rfl

theorem Used.transparent (hinv : EnvInv D Ω) {ρ : LLBC.Path} {X : LLBC.Value}
    {ℓ : LLBC.LoanId} (hX : LLBC.EnvRead Ω ρ X) (ht : TransparentLoan X)
    (hℓ : loan X = some ℓ) (hu : Used Ω ℓ) : Reach Ω (ρ ++ [LLBC.PathElem.loan]) := by
  obtain ⟨w, hw⟩ := ht.read
  obtain ⟨ρ', v, hreach, hread, hv⟩ := hu
  rcases hv with hv | hv
  · cases hinv.loanUnique _ _ _ _ ℓ hread hX hv hℓ
    cases LLBC.EnvRead.deterministic hread hX
    exact .child hreach hread hw (by simp) rfl
  · rcases borrowOf_cases hv with hv' | ⟨τ', hv'⟩
    · obtain ⟨ρ_l, v_l, hl, hlink⟩ := hinv.exclusiveLinked _ _ ℓ hread hv'
      cases hlink with
      | mutLoan h1 h2 _ =>
          subst h1 h2
          cases hv'
          cases hinv.loanUnique _ _ _ _ _ hl hX rfl hℓ
          cases LLBC.EnvRead.deterministic hl hX
          rcases ht with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
          · cases h
          · cases h
          · cases h
      | cyclicMutLoan h1 h2 _ =>
          subst h1 h2
          cases hv'
          cases hinv.loanUnique _ _ _ _ _ hl hX rfl hℓ
          cases LLBC.EnvRead.deterministic hl hX
          rcases ht with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
          · cases h
          · cases h
          · cases h
      | resLoan h1 h2 _ _ =>
          subst h1 h2
          cases hv'
          cases hinv.loanUnique _ _ _ _ _ hl hX rfl hℓ
          cases LLBC.EnvRead.deterministic hl hX
          exact .resBorrow hreach hread hl rfl
      | cyclicResLoan h1 h2 _ _ =>
          subst h1 h2
          cases hv'
          cases hinv.loanUnique _ _ _ _ _ hl hX rfl hℓ
          cases LLBC.EnvRead.deterministic hl hX
          exact .cyclicResBorrow hreach hread hl rfl
    · subst hv'
      obtain ⟨_, hsl, _⟩ := hinv.shrBorrowLoan _ _ _ _ _ hread hX hℓ
      subst hsl
      exact .shrBorrow hreach hread hX rfl

/-- Every location under the restricted σ is reached, or holds a loan whose
    identifier is reached. -/
theorem Loc.normσ_reach (hinv : EnvInv D Ω) {Ω_l : Env} {ρ : LLBC.Path} {π : Path}
    (h : Loc Ω_l Ω (Sim.normσ Ω σ) ρ π) :
    Reach Ω ρ ∨ ∃ X ℓ, LLBC.EnvRead Ω ρ X ∧ Sim.loan X = some ℓ ∧ Used Ω ℓ := by
  induction h with
  | binder hm hρ _ =>
      obtain ⟨_, hget⟩ := hm.get
      exact .inl (.root hget hρ)
  | loan hread hloan hσ => exact .inr ⟨_, _, hread, hloan, (normσ_loan_some hσ).1⟩
  | mutBorrow hread hσ hρ =>
      subst hρ
      exact .inl (Used.mutBorrow hinv hread (normσ_loan_some hσ).1)
  | cyclicMutBorrow hread hσ hρ =>
      subst hρ
      exact .inl (Used.cyclicMutBorrow hinv hread (normσ_loan_some hσ).1)
  | box hread hσ hρ _ =>
      subst hρ
      exact .inl (UsedBox.box hinv hread (normσ_box_some hσ).1)
  | field _ hread hf hρ _ ih =>
      subst hρ
      rcases ih with hr | ⟨X, ℓ, hX, hℓ, _⟩
      · obtain ⟨w, hw⟩ := hf.read
        exact .inl (.child hr hread hw (by simp) rfl)
      · cases LLBC.EnvRead.deterministic hX hread
        rcases hf with ⟨_, hv, _⟩ | ⟨_, _, _, _, hv, _⟩
        · subst hv
          cases hℓ
        · subst hv
          cases hℓ
  | transparentLoan _ hread ht hρ ih =>
      subst hρ
      rcases ih with hr | ⟨X, ℓ, hX, hℓ, hu⟩
      · obtain ⟨w, hw⟩ := ht.read
        exact .inl (.child hr hread hw (by simp) rfl)
      · cases LLBC.EnvRead.deterministic hX hread
        exact .inl (Used.transparent hinv hread ht hℓ hu)

/-- A loan at a location under the restricted σ has its σ entry defined. -/
theorem Loc.normσ_loan (hinv : EnvInv D Ω) {Ω_l : Env}
    (hrel : ∀ n, EnvRel D H Ω σ n Ω_l Ω) {ρ : LLBC.Path} {π : Path} {X : LLBC.Value}
    {ℓ : LLBC.LoanId} (h : Loc Ω_l Ω (Sim.normσ Ω σ) ρ π) (hX : LLBC.EnvRead Ω ρ X)
    (hℓ : Sim.loan X = some ℓ) : ∃ p, (Sim.normσ Ω σ).loan ℓ = some p := by
  have hu : Used Ω ℓ := by
    rcases h.normσ_reach hinv with hr | ⟨X', ℓ', hX', hℓ', hu⟩
    · exact ⟨_, _, hr, hX, .inl hℓ⟩
    · cases LLBC.EnvRead.deterministic hX hX'
      rw [hℓ] at hℓ'
      cases hℓ'
      exact hu
  obtain ⟨ρ', v, hreach, hread, hv⟩ := hu
  obtain ⟨_, _, hr⟩ := hreach.rel hinv (EnvRel.roots_all hrel) v hread 0
  rw [normσ_loan_of_used ⟨ρ', v, hreach, hread, hv⟩]
  exact hr.loan_defined hv

end BorrowCheck.PL.Sim

end
