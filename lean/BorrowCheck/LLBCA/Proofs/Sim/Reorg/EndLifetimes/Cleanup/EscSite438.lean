module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkDesc404
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ShrWrap

/-!
# ESC-WRAP at the activation site: a forgetting stop above the site's own reservation (round m438B)

`reports/bc3-wB-m438.md`; predecessor `reports/bc3-wB-m404.md` (ESC-WRAP, `Cleanup/EscWrap404.lean`).

A stop of the activation-site descent (`arlDesc_m329A`) at a node `N` typed by a forgetting rule
(Subtype-Bot, a Dead-Right rule) with no mutable borrow below it along a forgettability-transparent,
hard-free path was a residue of round m404B. When the transparent path from `N` reaches the
activation site's own reservation `RL(true, ℓ, α₀, α, τ_p, v_c, …, β, F)`, the site is realized by
ARL-LIFT (`Env.progress_forgSite_m438B`, `Cleanup/PostWalkKit.lean`): the reservation is forgettable
below `N` at some `(Α', ins')`, so its future `F` is (and `ins' = true` or `β` is dead), and

* inside an indirection the ARL-LIFT node `SL…SL(ARL(∅, τ_p, e, β, F, RL))` is forgettable at any
  index (`Value.arlLift_forgIn_m438B`), whatever guard `e` and wraps the site's own activation
  typing gives;
* outside one, `β` is dead, so `α` is (`α ≤ α₀ ≤ β₀ ≤ β`) and the content's kill-step form is a
  guard at the empty index (no wraps).

The node is compatible with the reservation (`Value.arlLift_compat_m438B`), so the stop's rule re-types
the rewritten stop node and the stop's rebuild re-checks the field. This file holds the BC side and
the refined case split `ArlEsc_m329A.split_m438B`; its residue `ArlEscRes_m438B` is m404B's minus that
case.

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- A dead lifetime is not live. -/
theorem BC.LftDead.not_liveOpt_m438B {Γ : BC.LftCtx} {a : Option Lifetime} (h : BC.LftDead Γ a) :
    ¬ BC.LftLiveOpt Γ a := by
  intro hl
  cases h with
  | dead ha hn =>
      subst ha
      exact hn hl
  | emptyDead ha =>
      subst ha
      exact hl

/-- **The view of an ARL-LIFT node is compatible with the reservation it wraps** (round m438B):
    shared loans and reserved loans are compatible with their contents. -/
theorem Value.arlLift_compat_m438B {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hpe : BC.Compat D τ_p e) (hcomp : BC.Compat D e (latestFuture τ_f τs_l))
    (hce : BC.Compat D v_c.toBC e) :
    ∀ L : List (LoanId × Option Lifetime),
      BC.Compat D (Value.shrWrap_m117C L (.activatedResLoan none τ_p e β (latestFuture τ_f τs_l)
          (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))).toBC
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC
  | [] => by
      simp only [Value.shrWrap_m117C, Value.toBC]
      have hcr : BC.Compat D (.resLoan (α >>= fun a => pure (BC.LftVar.free a)) τ_p v_c.toBC
          (β >>= fun a => pure (BC.LftVar.free a)) (latestFuture τ_f τs_l)) e :=
        .resLoan rfl (hpe.trans hce.symm) (hce.trans hcomp) hce
      exact .resLoan rfl hpe hcomp hcr.symm
  | (ℓ', γ) :: L => by
      have ih := Value.arlLift_compat_m438B (ℓ := ℓ) (α₀ := α₀) (β₀ := β₀) (α := α) (β := β)
        (v_c := v_c) (vis := vis) hpe hcomp hce L
      simp only [Value.shrWrap_m117C]
      exact .shrLoan (α := γ) (by simp only [Value.toBC]) ih

/-- **The view of an ARL-LIFT node is forgettable inside an indirection, at any index** (round
    m438B): Forgettable-SharedLoan and Forgettable-MutableLoan read no index and no deadness inside
    an indirection; the activated part `&∅ mut (τ_p | e)` is forgettable at any index (its
    content premise is inside an indirection, `BC.Forgettable.mutBorrow_inv`). -/
theorem Value.arlLift_forgIn_m438B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} (hD : D.WellFormed)
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hwm : (BC.Ty.mutBorrow none τ_p e).WellFormed D Δ)
    (hfv : BC.Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e))
    (hfF : ∀ Α', BC.Forgettable D Δ Γ Α' true (latestFuture τ_f τs_l)) :
    ∀ (L : List (LoanId × Option Lifetime)) (Α' : BC.LftSet),
      BC.Forgettable D Δ Γ Α' true
        (Value.shrWrap_m117C L (.activatedResLoan none τ_p e β (latestFuture τ_f τs_l)
          (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))).toBC
  | [], Α' => by
      obtain ⟨hsub, hfc⟩ := BC.Forgettable.mutBorrow_inv (β := none) hD hwm hfv
      simp only [Value.shrWrap_m117C, Value.toBC]
      exact .resLoan rfl (.mutBorrow (β := none) rfl hsub hfc.change_alpha_inside)
        (.mutLoan rfl (hfF Α') (.inl rfl))
  | (ℓ', γ) :: L, Α' => by
      have ih := Value.arlLift_forgIn_m438B (ℓ := ℓ) (α₀ := α₀) (β₀ := β₀) (α := α) (β := β)
        (v_c := v_c) (vis := vis) hD hwm hfv hfF L (Α' ∪ {γ})
      simp only [Value.shrWrap_m117C]
      exact .shrLoan (β := γ) (by simp only [Value.toBC]) ih (.inl rfl)

/-- A forgettability-transparent path is a loan spine (round m438B). -/
theorem Value.FSpine_m404B.loanSpine_m438B :
    ∀ (R : PathElems) {N : Value}, N.FSpine_m404B R → N.LoanSpineAlong false R
  | [], _, _ => trivial
  | e :: R, N, h => by
      cases N with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hR⟩ := h
              exact ⟨c, hc, Value.FSpine_m404B.loanSpine_m438B R hR⟩
          | _ => exact h.elim
      | box w =>
          cases e with
          | deref => exact Value.FSpine_m404B.loanSpine_m438B R (N := w) h
          | _ => exact h.elim
      | adt T n cn hdr τs vs ηs ζ φ =>
          cases cn with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c, hc, hR⟩ := h
                  exact ⟨c, hc, Value.FSpine_m404B.loanSpine_m438B R hR⟩
              | _ => exact h.elim
          | false =>
              cases e with
              | _ => exact h.elim
      | fakeMutLoan a w =>
          cases e with
          | loan => exact Value.FSpine_m404B.loanSpine_m438B R (N := w) h
          | _ => exact h.elim
      | shrLoan vis ℓ a w =>
          cases e with
          | loan => exact Value.FSpine_m404B.loanSpine_m438B R (N := w) h
          | _ => exact h.elim
      | ifThenElse s b w τi τ =>
          cases e with
          | ifThenElse => exact Value.FSpine_m404B.loanSpine_m438B R (N := w) h
          | _ => exact h.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hR⟩ := h
              exact ⟨c, hc, Value.FSpine_m404B.loanSpine_m438B R hR⟩
          | _ => exact h.elim
      | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow
      | resLoan | activatedResBorrow | activatedResLoan | cyclicResLoan | bot | fnPtr =>
          cases e with
          | _ => exact h.elim

/-- One step of a loan spine, re-extended below the child (round m438B; the converse of
    `Value.LoanSpineAlong.child_m404B`). -/
theorem Value.LoanSpineAlong.cons_m438B {act : Bool} {v c : Value} {e : PathElem}
    {Q Q' : PathElems} (h : v.LoanSpineAlong act (e :: Q)) (hc : v.childAt e = some c)
    (h' : c.LoanSpineAlong act Q') : v.LoanSpineAlong act (e :: Q') := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          exact ⟨c, hc, h'⟩
      | _ => exact h.elim
  | variants T n τs vs V =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          exact ⟨c, hc, h'⟩
      | _ => exact h.elim
  | box w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | adt T n cn hd τs vs ηs ζ φ =>
      cases cn with
      | true =>
          cases e with
          | field i =>
              simp only [Value.childAt] at hc
              exact ⟨c, hc, h'⟩
          | _ => exact h.elim
      | false =>
          cases e with
          | _ => exact h.elim
  | fakeMutLoan a w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | shrLoan vis ℓ a w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | resLoan res ℓ a₀ a τp w vis b₀ b τf τs =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact h'
          | _ => exact h.elim
      | false =>
          cases e with
          | _ => exact h.elim
  | ifThenElse s b w τi τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | activatedResBorrow α τ_p β τ_f w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h.1, h'⟩
      | _ => exact h.elim
  | activatedResLoan α τ_p τ_c β τ_f w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h.1, h'⟩
      | _ => exact h.elim
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
  | bot | fnPtr =>
      cases e with
      | _ => exact h.elim

/-- A loan spine to a node, then a loan spine below it, is a loan spine (round m438B). -/
theorem Value.LoanSpineAlong.append_m438B {act : Bool} :
    ∀ (R : PathElems) {v x : Value} {P : PathElems}, v.LoanSpineAlong act R → Read v R x →
      x.LoanSpineAlong act P → v.LoanSpineAlong act (R ++ P)
  | [], v, x, P, _, hr, hx => by
      cases Read.det hr (.base rfl rfl)
      exact hx
  | e :: R, _, _, _, h, hr, hx => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      exact h.cons_m438B hc
        (Value.LoanSpineAlong.append_m438B R (Value.LoanSpineAlong.child_m404B h hc) hcr hx)

/-- Proof-only (round m438B): **a mutable borrow below `N` along a forgettability-transparent
    path, written along a hard-free path** (`P₁` the path of `N` in `v`): the data of a
    DEAD-RIGHT-F step at a forgetting stop (`Env.FoldDeadRightAt.of_forgStop_m404B`), in ANY
    direction below the stop, not only towards the site. -/
def Value.ForgMB_m438B (v : Value) (P₁ : PathElems) (N : Value) : Prop :=
  ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), N.FSpine_m404B R ∧ Read N R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    v.HardFreeAlong_m404B (P₁ ++ R)

/-- Proof-only (round m438B): **the residue of ESC-WRAP after the site case**: the stops of
    `arlDesc_m329A` at which no step is derived. As `ArlEscRes_m404B` (i) RightForget at a live
    lifetime, at the reservation itself or strictly above it with no exact `StructAtD` image; (ii) at
    the reservation itself, a reserved-loan target; and (iii) a forgetting rule at a node `N` (the
    rule re-typing any forgettable compatible rewrite of `N`) below which NO mutable borrow lies along
    a forgettability-transparent path with a hard-free written path, in any direction
    (`¬ Value.ForgMB_m438B`), and the transparent path towards the site ends (iii-C) at a crossed
    live reservation, before any mutable borrow, or (iii-H) at a mutable borrow whose written path
    crosses a node with a hard initial lifetime (a live reservation above `N`). The transparent path
    reaching the end of the descent path is no residue at an activation site
    (`Env.progress_forgSite_m438B`). -/
def ArlEscRes_m438B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) : Prop :=
  ∃ (P₁ P₂ : PathElems) (N : Value) (A₁ : BC.LftSet) (t₁ : BC.Ty),
    P = P₁ ++ P₂ ∧ Read v P₁ N ∧ BC.SubtypeTF D Δ Γ A₁ N.toBC t₁ ∧
    (∀ u v', BC.SubtypeTF D Δ Γ A₁ u.toBC t₁ → Write v P₁ u v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    ((∃ (a : Option Lifetime) (τ' : BC.Ty), ¬ BC.LftDead Γ a ∧ t₁ = .mutLoan a τ' ∧
        BC.SubtypeTF D Δ (Γ.killOpt a) A₁ N.toBC τ' ∧ BC.Forgettable D Δ Γ A₁ true N.toBC ∧
        (P₂ = [] ∨ ¬ Value.StructAtD D true v t P₁ (.mutLoan a τ'))) ∨
      (P₂ = [] ∧ ∃ (a b : Option BC.LftVar) (p c f : BC.Ty), t₁ = .resLoan a p c b f) ∨
      (BC.Forgettable D Δ Γ A₁ false N.toBC ∧
        (∀ N' : Value, BC.Forgettable D Δ Γ A₁ false N'.toBC →
          BC.Compat D N'.toBC N.toBC → BC.SubtypeTF D Δ Γ A₁ N'.toBC t₁) ∧
        ¬ v.ForgMB_m438B P₁ N ∧
        ((∃ (R₁ R₂ : PathElems) (u : Value), P₂ = R₁ ++ .loan :: R₂ ∧ N.FSpine_m404B R₁ ∧
            Read N R₁ u ∧ u.IsLiveRes) ∨
          (∃ (R₁ R₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
            (τ_p_0 τ_p : BC.Ty) (w : Value), P₂ = R₁ ++ .deref :: R₂ ∧ N.FSpine_m404B R₁ ∧
            Read N R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
            ¬ v.HardFreeAlong_m404B (P₁ ++ R₁)))))

/-- Proof-only (round m438B): **a forgetting stop whose transparent path reaches the end of the
    descent path**, with no DEAD-RIGHT-F below it (`¬ Value.ForgMB_m438B`): the node `N` at `P₁`,
    the rest `R` of the path forgettability-transparent, the rule re-typing forgettable compatible
    rewrites, and the rebuild. -/
def ArlEscSite_m438B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) : Prop :=
  ∃ (P₁ R : PathElems) (N : Value) (A₁ : BC.LftSet) (t₁ : BC.Ty),
    P = P₁ ++ R ∧ Read v P₁ N ∧ BC.Forgettable D Δ Γ A₁ false N.toBC ∧
    (∀ N' : Value, BC.Forgettable D Δ Γ A₁ false N'.toBC →
      BC.Compat D N'.toBC N.toBC → BC.SubtypeTF D Δ Γ A₁ N'.toBC t₁) ∧
    (∀ u v', BC.SubtypeTF D Δ Γ A₁ u.toBC t₁ → Write v P₁ u v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    N.FSpine_m404B R ∧ ¬ v.ForgMB_m438B P₁ N

/-- **ESC-WRAP's case split, with the site case** (round m438B; `ArlEsc_m329A.split_m404B` with the
    DEAD-RIGHT-F search widened to every transparent direction below the stop, and its residue (iii)
    split by `Value.LoanSpineAlong.firstMB_m404B` towards the site): a stop of the descent is (1) a
    forgetting stop with a mutable borrow below it along a forgettability-transparent path, in any
    direction, on a hard-free written path (DEAD-RIGHT-F), (2) a forgetting stop whose transparent
    path reaches the end of the descent path (`ArlEscSite_m438B`; ARL-LIFT at an activation site),
    or (3) the residue `ArlEscRes_m438B`. -/
theorem ArlEsc_m329A.split_m438B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v : Value}
    {P : PathElems} {A : BC.LftSet} {t : BC.Ty} (hP : v.LoanSpineAlong false P)
    (h : ArlEsc_m329A D Δ Γ v P A t)
    (hrfx : ∀ (P₁ P₂ : PathElems) (N : Value) (A₁ : BC.LftSet) (a : Option Lifetime) (τ' : BC.Ty),
      P = P₁ ++ P₂ → P₂ ≠ [] → Read v P₁ N → ¬ BC.LftDead Γ a →
      BC.SubtypeTF D Δ (Γ.killOpt a) A₁ N.toBC τ' → BC.Forgettable D Δ Γ A₁ true N.toBC →
      ¬ Value.StructAtD D true v t P₁ (.mutLoan a τ')) :
    (∃ (P₁ P₂ R : PathElems) (N : Value) (A₁ : BC.LftSet) (t₁ : BC.Ty) (ℓ : LoanId)
        (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      P = P₁ ++ P₂ ∧ Read v P₁ N ∧
      BC.Forgettable D Δ Γ A₁ false N.toBC ∧
      (∀ N' : Value, BC.Forgettable D Δ Γ A₁ false N'.toBC →
        BC.Compat D N'.toBC N.toBC → BC.SubtypeTF D Δ Γ A₁ N'.toBC t₁) ∧
      (∀ u v', BC.SubtypeTF D Δ Γ A₁ u.toBC t₁ → Write v P₁ u v' →
        BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
      N.FSpine_m404B R ∧ Read N R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      v.HardFreeAlong_m404B (P₁ ++ R)) ∨
    ArlEscSite_m438B D Δ Γ v P A t ∨
    ArlEscRes_m438B D Δ Γ v P A t := by
  obtain ⟨P₁, P₂, N, A₁, t₁, rfl, hrN, hsN, hreb, hrule⟩ := h
  have hP₂ : N.LoanSpineAlong false P₂ := Value.LoanSpineAlong.suffix_m404B P₁ hP hrN
  /- a forgetting rule re-types a forgettable compatible rewrite: the three cases below it -/
  have forg : ∀ (hf : BC.Forgettable D Δ Γ A₁ false N.toBC)
      (hre : ∀ N' : Value, BC.Forgettable D Δ Γ A₁ false N'.toBC →
        BC.Compat D N'.toBC N.toBC → BC.SubtypeTF D Δ Γ A₁ N'.toBC t₁),
      (∃ (P₁' P₂' R : PathElems) (N₀ : Value) (A₀ : BC.LftSet) (t₀ : BC.Ty) (ℓ : LoanId)
          (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        P₁ ++ P₂ = P₁' ++ P₂' ∧ Read v P₁' N₀ ∧
        BC.Forgettable D Δ Γ A₀ false N₀.toBC ∧
        (∀ N' : Value, BC.Forgettable D Δ Γ A₀ false N'.toBC →
          BC.Compat D N'.toBC N₀.toBC → BC.SubtypeTF D Δ Γ A₀ N'.toBC t₀) ∧
        (∀ u v', BC.SubtypeTF D Δ Γ A₀ u.toBC t₀ → Write v P₁' u v' →
          BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
        N₀.FSpine_m404B R ∧ Read N₀ R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        v.HardFreeAlong_m404B (P₁' ++ R)) ∨
      ArlEscSite_m438B D Δ Γ v (P₁ ++ P₂) A t ∨
      ArlEscRes_m438B D Δ Γ v (P₁ ++ P₂) A t := by
    intro hf hre
    by_cases hg : v.ForgMB_m438B P₁ N
    · obtain ⟨R, ℓ, α₀, α, τ_p_0, τ_p, w, hs, hr, hh⟩ := hg
      exact .inl ⟨P₁, P₂, R, N, A₁, t₁, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, hrN, hf, hre, hreb, hs,
        hr, hh⟩
    rcases Value.LoanSpineAlong.firstMB_m404B P₂ N hP₂ with
      ⟨R₁, R₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, hs, hr⟩ | ⟨R₁, R₂, u, rfl, hs, hr, hu⟩ | hs
    · have hh : ¬ v.HardFreeAlong_m404B (P₁ ++ R₁) := fun hh =>
        hg ⟨R₁, ℓ, α₀, α, τ_p_0, τ_p, w, hs, hr, hh⟩
      exact .inr (.inr ⟨P₁, R₁ ++ .deref :: R₂, N, A₁, t₁, rfl, hrN, hsN, hreb,
        .inr (.inr ⟨hf, hre, hg, .inr ⟨R₁, R₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, hs, hr, hh⟩⟩)⟩)
    · exact .inr (.inr ⟨P₁, R₁ ++ .loan :: R₂, N, A₁, t₁, rfl, hrN, hsN, hreb,
        .inr (.inr ⟨hf, hre, hg, .inl ⟨R₁, R₂, u, rfl, hs, hr, hu⟩⟩)⟩)
    · exact .inr (.inl ⟨P₁, P₂, N, A₁, t₁, rfl, hrN, hf, hre, hreb, hs, hg⟩)
  rcases hrule with ⟨τ_b, rfl, hf, hcb, hwb⟩ | ⟨a, τ_p', τ_c', rfl, hd, hf, hpc, hcm⟩ |
      ⟨a, τ', rfl, hd, hf, hcm⟩ | hrf | hres
  · exact forg hf fun N' hf' hc' => .bot rfl rfl hf' (hcb.trans hc'.symm) hwb
  · exact forg hf fun N' hf' hc' => .mutBorrowDeadRight rfl hd hf' hpc (hc'.trans hcm)
  · exact forg hf fun N' hf' hc' => .shrBorrowDeadRight rfl hd hf' (hc'.trans hcm)
  · obtain ⟨a, τ', hd, rfl, hk, hf⟩ := hrf
    by_cases hP₂e : P₂ = []
    · exact .inr (.inr ⟨P₁, P₂, N, A₁, _, rfl, hrN, hsN, hreb,
        .inl ⟨a, τ', hd, rfl, hk, hf, .inl hP₂e⟩⟩)
    · exact .inr (.inr ⟨P₁, P₂, N, A₁, _, rfl, hrN, hsN, hreb, .inl ⟨a, τ', hd, rfl, hk, hf,
        .inr (hrfx P₁ P₂ N A₁ a τ' rfl hP₂e hrN hd hk hf)⟩⟩)
  · obtain ⟨hP₂, a, b, p, c, f, ht₁, -⟩ := hres
    exact .inr (.inr ⟨P₁, P₂, N, A₁, t₁, rfl, hrN, hsN, hreb,
      .inr (.inl ⟨hP₂, a, b, p, c, f, ht₁⟩)⟩)

/-- A type-level mutable loan layer at the end of a `StructAtD` image is peeled (landing reading). -/
theorem Value.StructAtD.peelMut_m438B {v : Value} {τ : BC.Ty} {P : PathElems}
    {a : Option BC.LftVar} {X : BC.Ty} (h : Value.StructAtD D true v τ P (.mutLoan a X)) :
    Value.StructAtD D true v τ P X :=
  Value.StructAtD.endExt_m404B h (fun _ _ => .tyMutLoan rfl .nil) (fun _ h => by cases h)

/-- A type-level shared loan layer at the end of a `StructAtD` image is peeled (landing reading). -/
theorem Value.StructAtD.peelShr_m438B {v : Value} {τ : BC.Ty} {P : PathElems}
    {a : Option BC.LftVar} {X : BC.Ty} (h : Value.StructAtD D true v τ P (.shrLoan a X)) :
    Value.StructAtD D true v τ P X :=
  Value.StructAtD.endExt_m404B h (fun _ _ => .tyShrLoan rfl .nil) (fun _ h => by cases h)

/-- **The image of a RightForget site's own typing is, after peeling type-level loan layers, a
    mutable loan at a live lifetime** (round m438B): from `&ρ mut σ ≤ X` (trans-free, `ρ` live)
    with `X` a `StructAtD` image at the site, some `StructAtD` image at the site is
    `mut_loan(ρ', τ')` with `ρ'` live — unless a peel reaches a reserved-loan type or a forgetting
    rule (the mutable loan forgettable outside an indirection). -/
theorem Value.StructAtD.siteMut_m438B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v : Value}
    {τ : BC.Ty} {P : PathElems} {ρ : Lifetime} {σ : BC.Ty} (hρ : BC.LftLive Γ ρ) :
    ∀ (n : Nat) {Α : BC.LftSet} {X : BC.Ty}, sizeOf X < n → Value.StructAtD D true v τ P X →
      BC.SubtypeTF D Δ Γ Α (.mutLoan (BC.LftVar.ofOpt (some ρ)) σ) X →
      (∃ (ρ' : Lifetime) (τ' : BC.Ty), BC.LftLive Γ ρ' ∧
        Value.StructAtD D true v τ P (.mutLoan (BC.LftVar.ofOpt (some ρ')) τ')) ∨
      ∃ (Α' : BC.LftSet) (Y : BC.Ty), Value.StructAtD D true v τ P Y ∧
        ((∃ (a b : Option BC.LftVar) (p c f : BC.Ty), Y = .resLoan a p c b f) ∨
          BC.Forgettable D Δ Γ Α' false (.mutLoan (BC.LftVar.ofOpt (some ρ)) σ))
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, Α, X, hn, hX, h => by
      have hlive : BC.LftLiveOpt Γ (some ρ) := hρ
      cases h with
      | refl he =>
          subst he
          exact .inl ⟨ρ, σ, hρ, hX⟩
      | @mutLoan _ _ _ _ α β τ₀ τ' h0 h1 hle hsub =>
          subst h1
          simp only [BC.LftVar.monadLift_eq_ofOpt, BC.Ty.mutLoan.injEq, BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          obtain ⟨b, rfl, hb⟩ : ∃ b, β = some b ∧ BC.LftLive Γ b := by
            have hl := BC.LftLiveOpt.of_le hlive hle
            cases β with
            | none => exact hl.elim
            | some b => exact ⟨b, rfl, hl⟩
          exact .inl ⟨b, τ', hb, by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hX⟩
      | @mutLoanRightForget _ _ _ _ α τ₀ τ' h0 h1 hk hf =>
          subst h0 h1
          by_cases hd : BC.LftDead Γ α
          · rw [BC.LftCtx.kill_eq_of_dead hd] at hk
            exact Value.StructAtD.siteMut_m438B hρ n (by simp at hn; omega)
              (Value.StructAtD.peelMut_m438B hX) hk
          · obtain ⟨b, rfl, hb⟩ : ∃ b, α = some b ∧ BC.LftLive Γ b := by
              cases α with
              | none => exact absurd (.emptyDead rfl) hd
              | some b =>
                  refine ⟨b, rfl, ?_⟩
                  by_contra hn'
                  exact hd (.dead rfl hn')
            exact .inl ⟨b, τ', hb, by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hX⟩
      | @mutLoanRight _ _ _ _ α τ₀ τ' h0 h1 hsub =>
          subst h0 h1
          by_cases hd : BC.LftDead Γ α
          · exact Value.StructAtD.siteMut_m438B hρ n (by simp at hn; omega)
              (Value.StructAtD.peelMut_m438B hX) hsub
          · obtain ⟨b, rfl, hb⟩ : ∃ b, α = some b ∧ BC.LftLive Γ b := by
              cases α with
              | none => exact absurd (.emptyDead rfl) hd
              | some b =>
                  refine ⟨b, rfl, ?_⟩
                  by_contra hn'
                  exact hd (.dead rfl hn')
            exact .inl ⟨b, τ', hb, by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hX⟩
      | @shrLoanRight _ _ _ _ α τ₀ τ' h0 h1 hsub =>
          subst h0 h1
          exact Value.StructAtD.siteMut_m438B hρ n (by simp at hn; omega)
            (Value.StructAtD.peelShr_m438B hX) hsub
      | resLoanRight h1 _ _ _ _ _ _ =>
          subst h1
          exact .inr ⟨Α, _, hX, .inl ⟨_, _, _, _, _, rfl⟩⟩
      | bot h0 h1 hf _ _ =>
          subst h0
          exact .inr ⟨Α, X, hX, .inr hf⟩
      | mutBorrowDeadRight _ _ hf _ _ => exact .inr ⟨Α, X, hX, .inr hf⟩
      | shrBorrowDeadRight _ _ hf _ => exact .inr ⟨Α, X, hX, .inr hf⟩
      | mutLoanDeadLeft h0 _ hd _ =>
          simp only [BC.LftVar.monadLift_eq_ofOpt, BC.Ty.mutLoan.injEq, BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          exact absurd hlive (BC.LftDead.not_liveOpt_m438B hd)
      | resBorrowRight h1 hm _ =>
          /- `&ρ mut σ` below a mutable-borrow type: only Dead-Right (forgettable outside) -/
          subst h1
          cases hm with
          | mutBorrowDeadRight _ _ hf _ _ => exact .inr ⟨Α, _, hX, .inr hf⟩
          | mutLoanDeadLeft h0 _ hd _ =>
              simp only [BC.LftVar.monadLift_eq_ofOpt, BC.Ty.mutLoan.injEq,
                BC.LftVar.ofOpt_inj] at h0
              obtain ⟨rfl, rfl⟩ := h0
              exact absurd hlive (BC.LftDead.not_liveOpt_m438B hd)
          | _ => simp_all
      | _ => simp_all

/-- **No live mutable-loan image at a RightForget site leaves only reserved-loan or forgetting
    images** (round m438B; `Value.StructAtD.siteMut_m438B` at the site's own typing): the record of
    what the residue `RfSiteRes_m438B`'s second disjunct means at a realizable RightForget site. -/
theorem Value.StructAtD.noSiteMut_m438B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v : Value}
    {τ : BC.Ty} {P : PathElems} {ρ : Lifetime} {σ τQ : BC.Ty} {ΑQ : BC.LftSet}
    (hρ : BC.LftLive Γ ρ) (hS : Value.StructAtD D true v τ P τQ)
    (h : BC.SubtypeTF D Δ Γ ΑQ (.mutLoan (BC.LftVar.ofOpt (some ρ)) σ) τQ)
    (hno : ¬ ∃ (ρ' : Lifetime) (τ' : BC.Ty), BC.LftLive Γ ρ' ∧
      Value.StructAtD D true v τ P (.mutLoan (BC.LftVar.ofOpt (some ρ')) τ')) :
    ∃ (Α' : BC.LftSet) (Y : BC.Ty), Value.StructAtD D true v τ P Y ∧
      ((∃ (a b : Option BC.LftVar) (p c f : BC.Ty), Y = .resLoan a p c b f) ∨
        BC.Forgettable D Δ Γ Α' false (.mutLoan (BC.LftVar.ofOpt (some ρ)) σ)) :=
  (Value.StructAtD.siteMut_m438B hρ (sizeOf τQ + 1) (Nat.lt_succ_self _) hS h).resolve_left hno

/-- Proof-only (round m438B): **the forgettability of a stop reaches the node `M` below it (at
    `R`) inside an indirection**: `M` is forgettable inside at some index `Α'` and every replacement
    forgettable inside at `Α'` keeps the stop node forgettable outside at `A₁` (the shape
    `BC.Forgettable.fspine_m404B` gives when the transparent path crosses a box). -/
def Value.ForgIn_m438B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (N : Value)
    (R : PathElems) (M : Value) (A₁ : BC.LftSet) : Prop :=
  ∃ Α' : BC.LftSet, BC.Forgettable D Δ Γ Α' true M.toBC ∧
    ∀ (Y' N' : Value), BC.Forgettable D Δ Γ Α' true Y'.toBC → Write N R Y' N' →
      BC.Forgettable D Δ Γ A₁ false N'.toBC

/-- Proof-only (round m438B): **the site shape at a RightForget node `M` that yields no step**: a
    forgetting stop at `N` (read at `P₁`) whose transparent path `R` reaches `M`, with no
    DEAD-RIGHT-F below it (`¬ Value.ForgMB_m438B`), and either the stop's forgettability does not
    reach `M` inside an indirection (`¬ Value.ForgIn_m438B`: the self-typed VML at a live lifetime
    is not forgettable outside), or the declared field type has no `StructAtD` image at `P` that is
    a mutable loan at a live lifetime (at a realizable RightForget site this means that its own
    image peels to a reserved-loan type or that `mut_loan(ρ, σ)` is forgettable outside,
    `Value.StructAtD.noSiteMut_m438B`). -/
def RfSiteRes_m438B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) (M : Value) : Prop :=
  ∃ (P₁ R : PathElems) (N : Value) (A₁ : BC.LftSet) (t₁ : BC.Ty),
    P = P₁ ++ R ∧ Read v P₁ N ∧ BC.Forgettable D Δ Γ A₁ false N.toBC ∧
    (∀ N' : Value, BC.Forgettable D Δ Γ A₁ false N'.toBC →
      BC.Compat D N'.toBC N.toBC → BC.SubtypeTF D Δ Γ A₁ N'.toBC t₁) ∧
    (∀ u v', BC.SubtypeTF D Δ Γ A₁ u.toBC t₁ → Write v P₁ u v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    N.FSpine_m404B R ∧ ¬ v.ForgMB_m438B P₁ N ∧
    (¬ Value.ForgIn_m438B D Δ Γ N R M A₁ ∨
      ¬ ∃ (ρ' : Lifetime) (τ' : BC.Ty), BC.LftLive Γ ρ' ∧
        Value.StructAtD D true v t P (.mutLoan (BC.LftVar.ofOpt (some ρ')) τ'))

/-- Proof-only (round m438B): **the residue of RF-DESC after round m438B** at a RightForget site
    `N` read at `P` in the field `v` typed `v ≤ t` at `A`: (a) as `RfDescRes_m404B` (a) — the
    field's own descent reaches `N` but no live mutable-loan layer of its target reached by
    target-side loan peels has an exact image whose self-typed VML re-checks; (b) the descent
    stops strictly above `N` at a residue stop of ESC-WRAP (`ArlEscRes_m438B`); or (c) it stops
    strictly above `N` at a forgetting rule whose transparent path reaches `N`, with no
    DEAD-RIGHT-F below the stop in any transparent direction, where the self-typed VML at a live
    mutable-loan image is not derived (`RfSiteRes_m438B`). -/
def RfDescRes_m438B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) (N : Value) : Prop :=
  (∃ (t' : BC.Ty) (A' : BC.LftSet), BC.SubtypeTF D Δ Γ A' N.toBC t' ∧ WDImg_m404B D v t P t' ∧
    (∀ u v', BC.SubtypeTF D Δ Γ A' u.toBC t' → Write v P u v' → BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    ¬ RfLeafX_m404B D Δ Γ v t P N A' t') ∨
  ArlEscRes_m438B D Δ Γ v P A t ∨ RfSiteRes_m438B D Δ Γ v P A t N

end BorrowCheck.LLBCA
