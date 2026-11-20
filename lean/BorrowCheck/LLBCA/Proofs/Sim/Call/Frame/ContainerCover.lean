module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillStepsV
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealEndOrc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Pin
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RevealCover
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicAnchors
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetReach
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.KillStepAnchored
public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.TcK
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterFormsTouch
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.VarPayloadClassM42

/-!
# The moved content below a typed container, from the cover of the receiving loan

A moving step of the cleanup run (a give-back) writes the content of a dying borrow at the place
of its loan. When the loan lies, in a frame below the current one, below a typed container whose
stored view BC sees, the kill-steps of the mutable borrows of the moved content cannot be read
off the container: a stored BC borrow type `&σ mut (π_p | π_c)` need not satisfy `π_c ≤ π_p`
(`reports/bc3-assess-container-fks.md`, CE-CF1). They come instead from the cover of the loan
that `outer_revealed_covered` gives (`Env.OuterRevealedCoveredAt`): its BC view is forgettable,
hence so is the BC view of the written cover, which is below it (Forgettable-Subtype); the
forgettability is transported back to the value (`transportForgettableBackward`), and
Forgettable-MutableBorrow gives the kill-step of each mutable borrow below it
(`Forgettable.killStep_or_pinnedAnchored`, through the anchored folds of an anchor-closed
context, `Env.AnchorFacts`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

theorem _root_.BorrowCheck.LLBCA.Path.append_empty (π : Path) : π ++ ([] : PathElems) = π := by
  cases π with
  | mk pos projs =>
      change (⟨pos, projs ++ []⟩ : Path) = ⟨pos, projs⟩
      rw [List.append_nil]

/-- `EnvWrite.iterate_outFrames_offset` at a given position of the frames at depth `k`. -/
theorem EnvWrite.iterate_outFrames_at {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (k : Nat) {π' : Path}
    (hp : π'.pos + Env.outOffset k Ω = π.pos) (hq : π'.projs = π.projs) :
    EnvRead (Env.outFrames^[k] Ω) π' old ∧
      EnvWrite (Env.outFrames^[k] Ω) π' new (Env.outFrames^[k] Ω') := by
  induction k generalizing Ω Ω' π with
  | zero =>
      obtain ⟨p, P⟩ := π'
      obtain ⟨q, Q⟩ := π
      simp only [Env.outOffset, Nat.add_zero] at hp hq
      subst hp hq
      exact ⟨hr, hw⟩
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      simp only [Env.outOffset] at hp
      have hle : Ω.curFrame.bindings.length ≤ π.pos := by omega
      exact ih (hr.outFrames_of_ge hle) (hw.outFrames_of_ge hle)
        (show π'.pos + Env.outOffset k Ω.outFrames = π.pos - Ω.curFrame.bindings.length by omega)
        hq

/-- A read crosses no forgettability source, or enters the content of a first one. -/
theorem _root_.BorrowCheck.LLBCA.Read.forgetFree_cover : ∀ {P : PathElems} {v x : Value},
    Read v P x → v.ForgetFreeAlong P ∨ ∃ Q e R z s, P = Q ++ e :: R ∧ Read v Q z ∧
      z.forgetSourceAt e = some s ∧ Read s R x
  | [], _, _, _ => .inl trivial
  | e :: P, v, x, h => by
      obtain ⟨c, hc, hcx⟩ := Read.cons_iff.mp h
      cases hf : v.forgetSourceAt e with
      | some s =>
          obtain rfl : s = c :=
            Option.some.inj ((Value.childAt_of_forgetSourceAt hf).symm.trans hc)
          exact .inr ⟨[], e, P, v, s, rfl, .base rfl rfl, hf, hcx⟩
      | none =>
          rcases Read.forgetFree_cover hcx with h' | ⟨Q, e', R, z, s, hP, hQ, hz, hR⟩
          · refine .inl ⟨hf, fun c' hc' => ?_⟩
            obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
            exact h'
          · exact .inr ⟨e :: Q, e', R, z, s, by simp [hP], Read.cons_iff.mpr ⟨c, hc, hQ⟩, hz, hR⟩

/-- A write below a forgettability source keeps the source and writes its content. -/
theorem _root_.BorrowCheck.LLBCA.Write.forgetSourceAt_cons {z z' new s : Value} {e : PathElem}
    {R : PathElems} (h : Write z (e :: R) new z') (hs : z.forgetSourceAt e = some s) :
    ∃ s', z'.forgetSourceAt e = some s' ∧ Write s R new s' := by
  cases h with
  | base hP _ => cases hP
  | virtualMutLoan hv hP hout hinner =>
      injection hP with he hR
      subst hv hout he hR
      simp only [Value.forgetSourceAt, Option.some.injEq] at hs ⊢
      subst hs
      exact ⟨_, rfl, hinner⟩
  | bot hv hP hout hinner =>
      injection hP with he hR
      subst hv hout he hR
      simp only [Value.forgetSourceAt, Option.some.injEq] at hs ⊢
      subst hs
      exact ⟨_, rfl, hinner⟩
  | deadMutBorrow hv hP hout hinner =>
      injection hP with he hR
      subst hv hout he hR
      simp only [Value.forgetSourceAt, Option.some.injEq] at hs ⊢
      subst hs
      exact ⟨_, rfl, hinner⟩
  | deadShrBorrow hv hP hout hinner =>
      injection hP with he hR
      subst hv hout he hR
      simp only [Value.forgetSourceAt, Option.some.injEq] at hs ⊢
      subst hs
      exact ⟨_, rfl, hinner⟩
  | @resLoan _ _ _ _ _ res _ _ _ _ _ _ _ _ _ _ _ hv hP hout hinner =>
      injection hP with he hR
      subst hv hout he hR
      cases res
      · simp only [Value.forgetSourceAt, Option.some.injEq] at hs ⊢
        subst hs
        exact ⟨_, rfl, hinner⟩
      · simp [Value.forgetSourceAt] at hs
  | cyclicResLoan hv hP hout hinner =>
      injection hP with he hR
      subst hv hout he hR
      simp only [Value.forgetSourceAt, Option.some.injEq] at hs ⊢
      subst hs
      exact ⟨_, rfl, hinner⟩
  | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan | shrLoan
  | activatedResBorrow | activatedResLoan | fieldTuple | fieldAdt | ifThenElse => subst_vars; simp_all [Value.forgetSourceAt]

/-- Dead fold anchors pass to the children other than a bottom's content. -/
theorem _root_.BorrowCheck.LLBCA.Value.AnchorsDead.child {Γ : BC.LftCtx} {v c : Value}
    {e : PathElem} (h : v.AnchorsDead Γ) (he : e ≠ .bot) (hc : v.childAt e = some c) :
    c.AnchorsDead Γ := by
  cases v with
  | deadMutBorrow | deadShrBorrow =>
      cases e with
      | bot => exact absurd rfl he
      | deref | loan | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  | var =>
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h
      | deref | loan | bot | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  | mutBorrow =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h
      | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h
      | deref | loan | bot | var | field _ | ifThenElse => simp [Value.childAt] at hc
  | pinnedMutBorrow =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h
      | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h
      | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  | fakeMutLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h
      | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  | shrLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h
      | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  | activatedResBorrow =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h
      | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  | resLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h
      | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  | activatedResLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h
      | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  | cyclicResLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h
      | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  | box =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h
      | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  | ifThenElse =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h
      | deref | loan | bot | var | cycle | field _ => simp [Value.childAt] at hc
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact Values.AnchorsDead.get h _ hk
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.childAt] at hc
  | adt T n cons hd τs vs ηs ζ φ =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          simp only [Value.AnchorsDead] at h
          obtain ⟨-, h⟩ := h
          obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact Values.AnchorsDead.get h _ hk
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.childAt] at hc
  | bot o τ =>
      cases e with
      | bot => exact absurd rfl he
      | deref | loan | var | cycle | field _ | ifThenElse =>
          cases o with | none | some _ => simp [Value.childAt] at hc

/-- Dead fold anchors pass along a read entering no bottom. -/
theorem _root_.BorrowCheck.LLBCA.Value.AnchorsDead.read {Γ : BC.LftCtx} :
    ∀ {P : PathElems} {v u : Value}, v.AnchorsDead Γ → PathElem.bot ∉ P → Read v P u →
      u.AnchorsDead Γ
  | [], v, u, h, _, hr => by
      obtain rfl : u = v := Read.det hr (.base rfl rfl)
      exact h
  | e :: P, _, _, h, hP, hr => by
      obtain ⟨c, hc, hcu⟩ := Read.cons_iff.mp hr
      simp only [List.mem_cons, not_or] at hP
      exact Value.AnchorsDead.read (h.child (Ne.symm hP.1) hc) hP.2 hcu

/-- A visible path enters no bottom. -/
theorem _root_.BorrowCheck.LLBCA.Value.VisibleAlong.bot_not_mem :
    ∀ {Q : PathElems} {v : Value}, v.VisibleAlong Q → PathElem.bot ∉ Q
  | [], _, _ => List.not_mem_nil
  | e :: Q, v, h => by
      obtain ⟨c, hc, hcQ⟩ := Value.visibleAlong_cons.mp h
      simp only [List.mem_cons, not_or]
      refine ⟨fun he => ?_, Value.VisibleAlong.bot_not_mem hcQ⟩
      subst he
      cases v with | _ => simp [Value.visibleChildAt] at hc

/-- A read crossing no forgettability source enters no bottom. -/
theorem _root_.BorrowCheck.LLBCA.Value.ForgetFreeAlong.bot_not_mem :
    ∀ {R : PathElems} {v x : Value}, v.ForgetFreeAlong R → Read v R x → PathElem.bot ∉ R
  | [], _, _, _, _ => List.not_mem_nil
  | e :: R, v, x, h, hr => by
      obtain ⟨c, hc, hcx⟩ := Read.cons_iff.mp hr
      simp only [List.mem_cons, not_or]
      refine ⟨fun he => ?_, Value.ForgetFreeAlong.bot_not_mem (h.2 c hc) hcx⟩
      subst he
      have h₁ := h.1
      cases v with
      | bot o τ =>
          cases o with | none | some _ => simp_all [Value.childAt, Value.forgetSourceAt]
      | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
          cases o with | none | some _ => simp_all [Value.childAt, Value.forgetSourceAt]
      | _ => simp [Value.childAt] at hc

/-- The first invisible step of a read crossing no forgettability source enters a var payload
    or a typed container. -/
theorem _root_.BorrowCheck.LLBCA.Value.forgetFree_visibleBlocked {y c : Value} {e : PathElem}
    (hc : y.childAt e = some c) (hv : y.visibleChildAt e = none)
    (hf : y.forgetSourceAt e = none) : (∃ name, y = .var name c) ∨ y.IsContentContainer := by
  rcases Value.visibleBlocked_cases hc hv with h | h | ⟨_, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact .inl h
  · refine .inr ?_
    cases y with
    | adt T n cons =>
        cases cons with
        | false => trivial
        | true => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp_all [Value.childAt, Value.visibleChildAt]
    | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow => trivial
    | _ => simp [Value.IsTypedContainer] at h
  · cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp_all [Value.childAt, Value.forgetSourceAt]
  · cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp_all [Value.childAt, Value.forgetSourceAt]
  · cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp_all [Value.childAt, Value.forgetSourceAt]
  · cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp_all [Value.childAt, Value.forgetSourceAt]
  · cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp_all [Value.childAt, Value.forgetSourceAt]
  · cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp_all [Value.childAt, Value.forgetSourceAt]

/-- The content of a PMB, a CMB or a folded value is not a bottom's. -/
theorem _root_.BorrowCheck.LLBCA.Value.IsContentContainer.childAt_ne_bot {y c : Value}
    {e : PathElem} (hcc : y.IsContentContainer) (hc : y.childAt e = some c) : e ≠ .bot := by
  rintro rfl
  cases y with
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | bot | fnPtr | ifThenElse =>
      simp_all [Value.IsContentContainer, Value.childAt]

/-- Proof-only: the facts of a give-back at `π_w` (the loan `v_w` of `Ω₁` it writes into) from
    which `outer_revealed_covered` covers the loan: it is not a mutable borrow, the run's
    `outer_revealed_covered` holds in `Ω₁`, and at an outer named binding the loan is invisible,
    with a hard initial lifetime neither frozen nor hidden, or an escaped cycle entry. -/
def Env.GiveBackCover (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (X : List Lifetime)
    (Ω₁ : Env) (π_w : Path) (v_w : Value) : Prop :=
  (∀ ℓ α₀ α τ_p_0 τ_p w, v_w ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Env.OuterRevealedCoveredAt D Δ Ξ X (Ξ.extend X []) Ω₁ ∧
    ∀ x root, (BC.Binder.named x, root) ∈ Ω₁.outFrames.bindings → Read root π_w.projs v_w →
      ¬ root.VisibleAlong π_w.projs ∧
        ((∃ a ∈ v_w.hardInitLfts, a ∉ Ξ.frozen ∧ a ∉ X) ∨ v_w.EscapedAt root π_w.projs)

/-- Proof-only: every mutable borrow of `v` lies below a forgettability source of `v` (the
    written value of ReorgEnd-ReservedBorrow-Cyclic: its content is below a cyclic reserved
    loan). -/
def _root_.BorrowCheck.LLBCA.Value.MutBorrowsSourced (v : Value) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Read v S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ v.ForgetFreeAlong S

/-- A node other than a mutable borrow whose children have their mutable borrows below
    forgettability sources has its own below forgettability sources. -/
theorem _root_.BorrowCheck.LLBCA.Value.MutBorrowsSourced.of_children {v : Value}
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, v ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hch : ∀ e d, v.childAt e = some d → d.MutBorrowsSourced) : v.MutBorrowsSourced := by
  intro S ℓ α₀ α τ_p_0 τ_p w hr hff
  cases S with
  | nil => exact hmb ℓ α₀ α τ_p_0 τ_p w (Read.det hr (.base rfl rfl)).symm
  | cons e S =>
      obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hr
      exact hch e d hd S ℓ α₀ α τ_p_0 τ_p w hdS (hff.2 d hd)

/-- The mutable borrows of a forgettability source's content lie below it. -/
theorem _root_.BorrowCheck.LLBCA.Value.MutBorrowsSourced.of_sources {v : Value}
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, v ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hsrc : ∀ e d, v.childAt e = some d → v.forgetSourceAt e ≠ none) : v.MutBorrowsSourced := by
  intro S ℓ α₀ α τ_p_0 τ_p w hr hff
  cases S with
  | nil => exact hmb ℓ α₀ α τ_p_0 τ_p w (Read.det hr (.base rfl rfl)).symm
  | cons e S =>
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hr
      exact hsrc e d hd hff.1

/-- Proof-only: **the kind of a moving step of the cleanup run** writing `new` at `π_w` over the
    node `v_w` of `Ω₁`: a give-back into a loan covered by `outer_revealed_covered`, or a write
    whose mutable borrows lie below forgettability sources of the written value. The other moving
    steps (MB-Keep, the cyclic conversions) carry the clauses below their site from the source's
    (`EndCarry.lean`, `CyclicConvert.lean`). -/
def Env.MovingWrite (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (X : List Lifetime)
    (Ω₁ : Env) (π_w : Path) (v_w new : Value) : Prop :=
  Env.GiveBackCover D Δ Ξ X Ω₁ π_w v_w ∨ new.MutBorrowsSourced

/-- Proof-only (`reports/bc3-hcs-design-v17.md` R5.2 (b)): every type-variable payload of `Ω`,
    anywhere, is frozen in the caller frozen set `Φ k` of every depth `k`. -/
def Env.VarFrozenAt (Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (k : Nat) (b : Binder × Value), b ∈ Ω.bindings → ∀ {P : PathElems} {name : String} {w : Value},
    Read b.2 P (.var name w) → w.Frozen (Env.frozenCtx (Φ k))

/-- `var_frozen` in a context `Γ₀` gives `Env.VarFrozenAt` at the constant family `Γ₀.frozen`. -/
theorem Env.VarFrozenAt.of_const {Γ₀ : BC.LftCtx} {Ω : Env}
    (h : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) :
    Env.VarFrozenAt (fun _ => Γ₀.frozen) Ω :=
  fun _ b hb _ _ _ hr => Value.Frozen.mono (Γ := Γ₀) (fun _ ha => ha) (h b hb hr)

/-- `var_frozen` in a context `Γ₀` gives `Env.VarFrozenAt` at every family above `Γ₀.frozen`. -/
theorem Env.VarFrozenAt.of_base {Γ₀ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hΦ : ∀ k, Γ₀.frozen ⊆ Φ k) : Env.VarFrozenAt Φ Ω :=
  fun k b hb _ _ _ hr => Value.Frozen.mono (Γ := Γ₀) (fun _ ha => hΦ k ha) (h b hb hr)

/-- **A mutable borrow below a var payload is not tracked**: both its initial and its current
    lifetime are in the caller frozen set of every depth. -/
theorem Env.VarFrozenAt.mutBorrow_frozen {Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.VarFrozenAt Φ Ω) (k : Nat) {b : Binder × Value} (hb : b ∈ Ω.bindings)
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read b.2 P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hm : PathElem.var ∈ P) :
    α₀ ∈ Φ k ∧ ∀ a, α = some a → a ∈ Φ k := by
  obtain ⟨Q, R, name, payload, hQ, hR, -⟩ := hr.var_ancestor hm
  have hf := (h k b hb hQ).read hR
  simp only [Value.Frozen] at hf
  refine ⟨hf.1, fun a ha => ?_⟩
  subst ha
  exact hf.2.1

/-- Proof-only (G-7, `reports/bc3-assess-g7.md` §2): the fold anchors of every binding of `Ω`
    are closed (`Value.AnchorClosed`) and contained (`Value.AnchorsContained`) in `K`. For a state
    of the cleanup run and `K = Γ^Ω`, both hold (`Env.anchorClosed_of_mem`, `hidden_wf_end`). -/
def Env.AnchorFacts (K : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.AnchorClosed K ∧ p.2.AnchorsContained K

/-- Proof-only (G-7, `reports/bc3-w1-r3.md`): the content of **every** pinned mutable borrow of
    `v` has dead fold anchors in `K` (`Value.AnchorsDead`), whatever its initial lifetime. It is
    `Value.PmbAnchorsHiddenG` at the trivial guard (`Value.PmbAnchorsHidden K v` without "the
    initial lifetime is live in `K`"), and holds
    at every state of the cleanup run in the run context (`Call/Frame/R3PmbDeadAll.lean`). -/
def _root_.BorrowCheck.LLBCA.Value.PmbDeadAll (K : BC.LftCtx) (v : Value) : Prop :=
  Value.PmbAnchorsHiddenG (fun _ => True) K v

/-- **No pinned anchored residue** (G-7): below a pinned mutable borrow whose content has dead fold
    anchors, a fold read along a bottom-free path of the content has a dead anchor, so it is not
    `Value.PinnedAnchoredAt`. -/
theorem _root_.BorrowCheck.LLBCA.Value.PmbDeadAll.not_pinnedAnchoredAt {K : BC.LftCtx}
    {v : Value} (h : Value.PmbDeadAll K v) {Q : PathElems} {y : Value} :
    ¬ Value.PinnedAnchoredAt K v Q y := by
  rintro ⟨T, n, cons, αs, τs, υs, ηs, z, φ, rfl, hz, Q₀, Q₁, ℓ, α₀, β, τ_p_0, τ_p, τ_c, u, -,
    hbot, hpmb, hu⟩
  exact BC.LftDead.some_iff.mp (hu.anchorsDead hbot (h Q₀ ℓ α₀ β τ_p_0 τ_p τ_c u hpmb trivial)).1 hz

/-- Proof-only: the killed form the cover route of `Env.CallerContainerBelow.of_write_core` leaves
    open, for a borrow of a live current lifetime below the moving site (`π'` at depth `k`, in the
    binding `root` before and `root'` after): below a var payload, or below an anchored fold with
    a live anchor reached through the content of a pinned mutable borrow below a bottom
    (`Value.PinnedAnchoredAt`, the residue of `Forgettable.killStep_or_pinnedAnchored`), or when
    the loan given back into lies below a var payload. Only the
    borrows tracked against the caller frozen set `Φk` of depth `k` ask it
    (`reports/bc3-hcs-design-v17.md` R5.2 (c)): one of their initial and current lifetimes is not
    in `Φk`. -/
def Env.ContainerKillResidual (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (X : List Lifetime)
    (Φk : Finset Lifetime) (k : Nat) (Ω₁ Ω' : Env) (π' : Path) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w root root' : Value),
    (Env.outFrames^[k] Ω₁).lookup π'.pos = some root →
    (Env.outFrames^[k] Ω').lookup π'.pos = some root' →
    Read root' (π'.projs ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → α ≠ none →
    (α₀ ∉ Φk ∨ ∃ a, α = some a ∧ a ∉ Φk) →
    ((∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y d : Value),
        π'.projs ++ S = Q ++ e :: R ∧ Read root' Q y ∧ y.childAt e = some d ∧
        Read d R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∃ name, y = .var name d) ∨
          (Value.PinnedAnchoredAt (Ξ.extend X []) root' Q y ∧ PathElem.bot ∈ Q))) ∨
      (∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y c : Value),
        π'.projs = Q ++ e :: R ∧ Read root Q y ∧ y.childAt e = some c ∧
        ∃ name, y = .var name c)) →
    HasType D Δ ((Ξ.extend X []).killOpt α) ∅ w τ_p

/-- Proof-only: the live form below the moving site, or a pending `Pd`, for the borrows that ask
    it (`Env.CallerContainerBelow`'s clause 1). The plain instance (`Pd = fun _ => False`) is the
    one used. -/
def Env.ContainerLive (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (F : Finset Lifetime)
    (X : List Lifetime) (Pd : Path → Prop) (E : Env) (π : Path) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead E (π ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ E.VisiblePath (π ++ S) →
    E.OutsideCurFrame (π ++ S) → α₀ ∈ F → α₀ ∉ Ξ.thaw.frozen →
    (α = none ∨ ¬ E.InsideFoldedHiding (π ++ S) α₀) →
    (α = none ∨ E.InsideFoldedNotHiding (π ++ S) α₀) →
    HasType D Δ (Ξ.thaw.extend X []) ∅ w τ_p ∨ Pd (π ++ S)

/-- **The killed form at the current lifetime below the site of a write**, in the state it
    reaches, at depth `k`: the cover route of `Env.CallerContainerBelow.of_write_core`, up to its
    residual `Env.ContainerKillResidual`. It holds for every live mutable borrow there, whatever
    its initial lifetime: it is also the outer-view kill-step of FKS v2 (O3). -/
theorem Env.killAtView_of_write {Ξ : BC.LftCtx} {X : List Lifetime} {Ω₁ Ω' : Env} {π_w : Path}
    {v_w new : Value} (k : Nat) {π' : Path}
    (hD : D.WellFormed) (hf : Env.CleanupFacts D Δ (Ξ.extend X []) Ω')
    (hX : ∀ a ∈ Ω'.hidden, a ∈ X) (hr : EnvRead Ω₁ π_w v_w) (hw : EnvWrite Ω₁ π_w new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Ξ.extend X []) Α new.toBC v_w.toBC)
    (hp : π'.pos + Env.outOffset k Ω₁ = π_w.pos) (hq : π'.projs = π_w.projs)
    {Φk : Finset Lifetime} (hcase : Env.MovingWrite D Δ Ξ X Ω₁ π_w v_w new)
    (hA : Env.AnchorFacts (Ξ.extend X []) Ω')
    (hkill : Env.ContainerKillResidual D Δ Ξ X Φk k Ω₁ Ω' π')
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hx : EnvRead (Env.outFrames^[k] Ω') (π' ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hout : (Env.outFrames^[k] Ω').OutsideCurFrame (π' ++ S)) (hα : α ≠ none)
    (htr : α₀ ∉ Φk ∨ ∃ a, α = some a ∧ a ∉ Φk) :
    HasType D Δ ((Ξ.extend X []).killOpt α) ∅ w τ_p := by
  obtain ⟨hwfb, hanon, hancb, Γv, hval⟩ := hf
  obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k hp hq
  obtain ⟨root, hl, hrd⟩ : ∃ root, (Env.outFrames^[k] Ω₁).lookup π'.pos = some root ∧
      Read root π'.projs v_w := by
    cases hr' with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨root₀, root', hl₀, hwr, hE⟩ : ∃ root₀ root',
      (Env.outFrames^[k] Ω₁).lookup π'.pos = some root₀ ∧ Write root₀ π'.projs new root' ∧
      Env.outFrames^[k] Ω' = (Env.outFrames^[k] Ω₁).update π'.pos root' := by
    cases hw' with
    | base hl₀ hwr hE => exact ⟨_, _, hl₀, hwr, hE⟩
  have h₀ : root₀ = root := Option.some.inj (hl₀.symm.trans hl)
  subst root₀
  obtain ⟨⟨b, r⟩, hget, hrb⟩ := Option.map_eq_some_iff.mp hl
  change r = root at hrb
  rw [hrb] at hget
  have hget' : (Env.outFrames^[k] Ω').bindings[π'.pos]? = some (b, root') := by
    rw [hE, Env.bindings_update _ _ _ hget, List.getElem?_set_self
      (List.getElem?_eq_some_iff.mp hget).1]
  have hmem' : (b, root') ∈ Ω'.bindings :=
    Env.mem_bindings_of_mem_iterate_outFrames k (List.mem_of_getElem? hget')
  have hrr : Read root' (π'.projs ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hx with
    | base hl' hrd' =>
        have h' : (Env.outFrames^[k] Ω').lookup π'.pos = some root' := by
          simp [Env.lookup, hget']
        obtain rfl := Option.some.inj (hl'.symm.trans h')
        exact hrd'
  have hwf' := hwfb _ hmem'
  have hval' := hval _ hmem'
  have hanc' := hancb _ hmem'
  have hlive' : ∀ η ∈ root'.hidden, η ∈ (Ξ.extend X []).live := fun η hη =>
    (BC.LftCtx.extend_nil_live _ _ η).2 (Or.inr (hX η (List.mem_flatMap.mpr ⟨_, hmem', hη⟩)))
  /- From a forgettable node on the path, the kill-step at the current lifetime, or the borrow
     lies below a var payload or below a pinned anchored fold with a bottom above it. -/
  have hfrom : ∀ {A B : PathElems} {t : Value} {Α : BC.LftSet} {inside : Bool},
      A ++ B = π'.projs ++ S → Read root' A t → Forgettable D Δ (Ξ.extend X []) Α inside t →
      Read t B (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      HasType D Δ ((Ξ.extend X []).killOpt α) ∅ w τ_p ∨
        ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y d : Value),
          π'.projs ++ S = Q ++ e :: R ∧ Read root' Q y ∧ y.childAt e = some d ∧
          Read d R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
          ((∃ name, y = .var name d) ∨
            (Value.PinnedAnchoredAt (Ξ.extend X []) root' Q y ∧ PathElem.bot ∈ Q)) := by
    intro A B t Α inside hAB hAt hft hB
    obtain ⟨hac, hcont⟩ := hA _ hmem'
    rcases Forgettable.killStep_or_pinnedAnchored hD hwf' hlive' hac hcont hAt
        (.inl ⟨_, _, hft⟩) hB with
      hk | ⟨Q, e, R', y, d, hP, hQ, hyd, hdR, hb⟩
    · exact .inl hk
    refine .inr ⟨Q, e, R', y, d, by rw [← hAB, hP], hQ, hyd, hdR, hb.imp_right fun hpin => ⟨hpin, ?_⟩⟩
    /- outside bottoms, the fold anchors are dead (`hidden_wf_end`), and a pinned anchored fold's
       anchor is live -/
    by_contra hbot
    obtain ⟨T, n, cons, αs, τs, υs, ηs, z, φ, rfl, hz, -⟩ := hpin
    have hdead := (hanc'.read hbot hQ).1
    exact BC.LftDead.not_live hdead hz
  have hcore : HasType D Δ ((Ξ.extend X []).killOpt α) ∅ w τ_p ∨
      (∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y d : Value),
        π'.projs ++ S = Q ++ e :: R ∧ Read root' Q y ∧ y.childAt e = some d ∧
        Read d R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∃ name, y = .var name d) ∨
          (Value.PinnedAnchoredAt (Ξ.extend X []) root' Q y ∧ PathElem.bot ∈ Q))) ∨
      (∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y c : Value),
        π'.projs = Q ++ e :: R ∧ Read root Q y ∧ y.childAt e = some c ∧
        ∃ name, y = .var name c) := by
    cases b with
    | anon =>
        have h₀ := hfrom (A := []) rfl (.base rfl rfl) (hanon hmem' rfl) hrr
        exact h₀.imp_right Or.inl
    | named x => ?_
    have hcur : (Env.outFrames^[k] Ω₁).curFrame.bindings.length ≤ π'.pos := by
      have h₁ : (Env.outFrames^[k] Ω').curFrame.bindings.length ≤ π'.pos := hout
      rw [hE, Env.curFrame_bindings_length_update] at h₁
      exact h₁
    have hm₁ : (BC.Binder.named x, root) ∈ Ω₁.outFrames.bindings :=
      Env.mem_outFrames_of_iterate k (Env.mem_outFrames_of_ge hcur hget)
    rcases Read.forgetFree_cover hrd with hff | ⟨Q₁, e₁, R₁, z, s, hP, hz, hzs, -⟩
    swap
    · -- a forgettability source above the loan
      rw [hP] at hwr
      obtain ⟨z₀, z', hz₀, hwz, hwroot⟩ := Write.split hwr
      obtain rfl : z₀ = z := Read.det hz₀ hz
      obtain ⟨s', hzs', -⟩ := Write.forgetSourceAt_cons hwz hzs
      have hrz' : Read root' Q₁ z' := hwroot.readback
      obtain ⟨Α', inside, hfs⟩ := (hwf'.read_at hrz' hD).forgetSource hzs'
      have hA : Read root' (Q₁ ++ [e₁]) s' :=
        hrz'.append (Read.cons_iff.mpr ⟨s', Value.childAt_of_forgetSourceAt hzs', .base rfl rfl⟩)
      have hAB : (Q₁ ++ [e₁]) ++ (R₁ ++ S) = π'.projs ++ S := by rw [hP]; simp
      obtain ⟨m, hm, hmB⟩ := Read.split (hAB ▸ hrr)
      obtain rfl := Read.det hm hA
      exact (hfrom hAB hA hfs hmB).imp_right Or.inl
    rcases hcase with hgb | hsrc
    swap
    · -- the written value's mutable borrows lie below its forgettability sources
      have hnew : Read root' π'.projs new := hwr.readback
      obtain ⟨m, hm, hmS⟩ := Read.split hrr
      obtain rfl := Read.det hm hnew
      rcases Read.forgetFree_cover hmS with hff | ⟨Q₁, e₁, R₁, z, s, hP, hz, hzs, -⟩
      · exact absurd hff (hsrc S ℓ α₀ α τ_p_0 τ_p w hmS)
      have hrz : Read root' (π'.projs ++ Q₁) z := hnew.append hz
      obtain ⟨Α', inside, hfs⟩ := (hwf'.read_at hrz hD).forgetSource hzs
      have hA : Read root' ((π'.projs ++ Q₁) ++ [e₁]) s :=
        hrz.append (Read.cons_iff.mpr ⟨s, Value.childAt_of_forgetSourceAt hzs, .base rfl rfl⟩)
      have hAB : ((π'.projs ++ Q₁) ++ [e₁]) ++ R₁ = π'.projs ++ S := by rw [hP]; simp
      obtain ⟨m', hm', hmB⟩ := Read.split (hAB ▸ hrr)
      obtain rfl := Read.det hm' hA
      exact (hfrom hAB hA hfs hmB).imp_right Or.inl
    obtain ⟨hn, horc, hob⟩ := hgb
    obtain ⟨hnvis, hdy⟩ := hob x root hm₁ (hq ▸ hrd)
    rcases Read.visibleAlong_cover' hrd with hvis | ⟨Q, e, R0, y, c₀, hP, hQv, hQ, hyc, hyv, hR0⟩
    · exact absurd (hq ▸ hvis) hnvis
    have hffy : y.ForgetFreeAlong (e :: R0) := by
      rw [hP] at hff
      exact hff.right_of_read hQ
    by_cases hcc : y.IsContentContainer
    swap
    · -- the loan lies below a var payload
      exact .inr (.inr ⟨Q, e, R0, y, c₀, hP, hQ, hyc,
        (Value.forgetFree_visibleBlocked hyc hyv hffy.1).resolve_right hcc⟩)
    -- the loan lies below a PMB/CMB/folded container: its cover
    have hdy' : (∃ a ∈ v_w.hardInitLfts, a ∉ Ξ.frozen ∧ a ∉ X) ∨
        v_w.EscapedAt root (Q ++ e :: R0) := by
      rw [← hP, hq]
      exact hdy
    have hff' : root.ForgetFreeAlong (Q ++ e :: R0) := by rw [← hP]; exact hff
    obtain ⟨R₁, R₂, w₀, hR0eq, hw₀, Α, inside, hbf⟩ :=
      horc x root Q e R0 y c₀ v_w hm₁ hQv hQ hcc hyc hR0 hff' hn hdy'
    have hA0 : Read root (Q ++ e :: R₁) w₀ := hQ.append (Read.cons_iff.mpr ⟨c₀, hyc, hw₀⟩)
    have hPA : π'.projs = (Q ++ e :: R₁) ++ R₂ := by rw [hP, hR0eq]; simp
    rw [hPA] at hwr hrd
    obtain ⟨wa, w₀', hwa, hwt, hwroot⟩ := Write.split hwr
    obtain rfl : wa = w₀ := Read.det hwa hA0
    have hrw' : Read root' (Q ++ e :: R₁) w₀' := hwroot.readback
    obtain ⟨m, hm, hR2⟩ := Read.split hrd
    obtain rfl := Read.det hm hA0
    have hbt : BC.Forgettable D Δ.toBC (Ξ.extend X []) Α true w₀'.toBC := by
      have h' := BC.Forgettable.subtype (Write.subtype_back_le hwt hR2 hsub Α) hbf
      cases inside
      · exact h'.inside_true
      · exact h'
    have he : e ≠ .bot := Value.IsContentContainer.childAt_ne_bot hcc hyc
    have hbot : PathElem.bot ∉ Q ++ e :: R₁ := by
      have hc₀ : c₀.ForgetFreeAlong R₁ := by
        have h₁ := hffy.2 c₀ hyc
        rw [hR0eq] at h₁
        exact h₁.left_of_append
      simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨hQv.bot_not_mem, Ne.symm he, hc₀.bot_not_mem hw₀⟩
    have hwf₀ := hwf'.read_at hrw' hD
    have hHL : w₀'.HiddenLive (Ξ.extend X []) := fun η hη => hlive' η (hrw'.hidden_subset η hη)
    have hAD : w₀'.AnchorsDead (Ξ.extend X []) := hanc'.read hbot hrw'
    have hft := transportForgettableBackward hD hwf₀ (hval'.read hrw') rfl
      hbt.change_alpha_inside hHL hAD
    have hAB : (Q ++ e :: R₁) ++ (R₂ ++ S) = π'.projs ++ S := by rw [hPA]; simp
    obtain ⟨m', hm', hmB⟩ := Read.split (hAB ▸ hrr)
    obtain rfl := Read.det hm' hrw'
    exact (hfrom hAB hrw' hft hmB).imp_right Or.inl
  have hl' : (Env.outFrames^[k] Ω').lookup π'.pos = some root' := by simp [Env.lookup, hget']
  exact hcore.elim id (hkill S ℓ α₀ α τ_p_0 τ_p w root root' hl hl' hrr hα htr)

/-- **The clauses below the moving site of a give-back, from the cover of its receiving loan**
    (`reports/bc3-assess-container-fks.md` §Q5). The moving step writes `new` (below `v_w` in
    BC) at the place `π_w` of the loan `v_w` of `Ω₁`, reaching `Ω'`. A tracked mutable borrow of
    the written content, in the frames at depth `k`, has its kill-step at its current lifetime:
    - in an anonymous binding, from its droppability;
    - below a forgettability source above the loan, from the source's local WF;
    - otherwise the loan lies below a typed container at a visible path. For a PMB/CMB/folded
      container, `outer_revealed_covered` (`horc`) gives a cover of the loan with a forgettable
      BC view; the written cover is below it (`Write.subtype_back_le`), hence forgettable
      (Forgettable-Subtype), and so is the cover itself (`transportForgettableBackward`).
    From a forgettable context, `Forgettable.killStep_or_pinnedAnchored` gives the kill-step,
    through the PMB/CMB contents and the folds on the way (anchored ones by `Env.AnchorFacts`),
    up to `Env.ContainerKillResidual`; the killed form follows by
    `HasType.kill_le`, and the live form when the current lifetime is `∅`. -/
private theorem Env.CallerContainerBelow.of_write_core {Ξ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Pd : Path → Prop} {Ω₁ Ω' : Env} {π_w : Path} {v_w new : Value}
    (k : Nat) {π' : Path}
    (hD : D.WellFormed) (hf : Env.CleanupFacts D Δ (Ξ.extend X []) Ω')
    (hX : ∀ a ∈ Ω'.hidden, a ∈ X) (hr : EnvRead Ω₁ π_w v_w) (hw : EnvWrite Ω₁ π_w new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Ξ.extend X []) Α new.toBC v_w.toBC)
    (hp : π'.pos + Env.outOffset k Ω₁ = π_w.pos) (hq : π'.projs = π_w.projs)
    {Φk : Finset Lifetime} (hdisj : Disjoint F Φk)
    (hcase : Env.MovingWrite D Δ Ξ X Ω₁ π_w v_w new) (hA : Env.AnchorFacts (Ξ.extend X []) Ω')
    (hkill : Env.ContainerKillResidual D Δ Ξ X Φk k Ω₁ Ω' π')
    (hlive : Env.ContainerLive D Δ Ξ F X Pd (Env.outFrames^[k] Ω') π') :
    Env.CallerContainerBelow D Δ Ξ.thaw F X Pd (Env.outFrames^[k] Ω') π' := by
  have hle : BC.Ctx.Le (Ξ.extend X []) (Ξ.thaw.extend X []) := BC.Ctx.Le.extend_thaw Ξ X
  intro S ℓ α₀ α τ_p_0 τ_p w _ _ _ _ _ hx hnv hout hF hfr _ _ _ _ _ _ hfold
  have hk : α ≠ none → HasType D Δ ((Ξ.extend X []).killOpt α) ∅ w τ_p := fun hα =>
    Env.killAtView_of_write k hD hf hX hr hw hsub hp hq hcase hA hkill hx hout hα
      (.inl (Finset.disjoint_left.mp hdisj hF))
  have hvMB := Env.wellFormed_read_at
    (fun p hp => hf.1 p (Env.mem_bindings_of_mem_iterate_outFrames k hp)) hx hD
  exact ⟨fun ha => hlive S ℓ α₀ α τ_p_0 τ_p w hx hnv hout hF hfr hfold ha,
    fun hα => HasType.mono (hle.kill (some α₀)) (HasType.kill_le (hk hα) hvMB.1)⟩

/-- Proof-only (round 28): **the provenance of the last write of a moving End step** (the eight
    `hbelowO` sites of `Env.KillCarry.reorgEndStep`): a give-back, tied to its rule's premises
    (`Env.GiveBackLast_oft`), or ReservedBorrow-Cyclic, which relabels a reserved loan's content
    (the content `v_c` is kept but for the reserved borrow it converts). -/
inductive Env.MovingWriteProv (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Env → Path → Value → Prop where
  | giveBack {Ω₁ : Env} {π : Path} {nv : Value} (h : Env.GiveBackLast_oft D Δ Γ Ω Ω' Ω₁ π nv) :
      Env.MovingWriteProv D Δ Γ Ω Ω' Ω₁ π nv
  | resBorrowCyclic {π_l : Path} {Pi_b : PathElems} {res_l res_b vis : Bool} {ℓ : LoanId}
      {Α_c : BC.LftSet} {α₀ α_b β₀ : Lifetime} {α_l β_b β_l : Option Lifetime}
      {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
      {v_c v'_c : Value}
      (hl : EnvRead Ω π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l))
      (hrb : Read v_c Pi_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b))
      (hdc : BC.LftDead Γ (some α₀))
      (hwi : Write v_c Pi_b (if res_b then
          .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
            (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
        else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b) v'_c)
      (hw : EnvWrite Ω π_l (if res_l then .activatedResLoan α_l τ_p_l v'_c.toBC β_l
            (latestFuture τ_f_l τ_s_l)
            (if (vis && β_l.isNone) = true then
              Value.fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀)
                τ_f_l τ_s_l v'_c)
            else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
          else if (vis && β_l.isNone) = true then
              Value.fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀)
                τ_f_l τ_s_l v'_c)
            else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c) Ω') :
      Env.MovingWriteProv D Δ Γ Ω Ω' Ω π_l (if res_l then .activatedResLoan α_l τ_p_l v'_c.toBC β_l
            (latestFuture τ_f_l τ_s_l)
            (if (vis && β_l.isNone) = true then
              Value.fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀)
                τ_f_l τ_s_l v'_c)
            else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
          else if (vis && β_l.isNone) = true then
              Value.fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀)
                τ_f_l τ_s_l v'_c)
            else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)

/-- Proof-only (round m32): the ReservedBorrow-Cyclic provenance of
    `Env.MovingWriteProv.resBorrowCyclic`, alone (the provenance of `belowWriteRBAct`). -/
inductive Env.RBCyclicProvM32 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Path → Value → Prop where
  | resBorrowCyclic {π_l : Path} {Pi_b : PathElems} {res_l res_b vis : Bool} {ℓ : LoanId}
      {Α_c : BC.LftSet} {α₀ α_b β₀ : Lifetime} {α_l β_b β_l : Option Lifetime}
      {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
      {v_c v'_c : Value}
      (hl : EnvRead Ω π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l))
      (hrb : Read v_c Pi_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b))
      (hdc : BC.LftDead Γ (some α₀))
      (hwi : Write v_c Pi_b (if res_b then
          .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
            (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
        else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b) v'_c)
      (hw : EnvWrite Ω π_l (if res_l then .activatedResLoan α_l τ_p_l v'_c.toBC β_l
            (latestFuture τ_f_l τ_s_l)
            (if (vis && β_l.isNone) = true then
              Value.fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀)
                τ_f_l τ_s_l v'_c)
            else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
          else if (vis && β_l.isNone) = true then
              Value.fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀)
                τ_f_l τ_s_l v'_c)
            else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c) Ω') :
      Env.RBCyclicProvM32 D Δ Γ Ω Ω' π_l (if res_l then .activatedResLoan α_l τ_p_l v'_c.toBC β_l
            (latestFuture τ_f_l τ_s_l)
            (if (vis && β_l.isNone) = true then
              Value.fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀)
                τ_f_l τ_s_l v'_c)
            else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
          else if (vis && β_l.isNone) = true then
              Value.fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀)
                τ_f_l τ_s_l v'_c)
            else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)

/-- Proof-only: **the open live forms of the cover route**
    (`Env.CallerContainerBelow.residual_open_live_TODO`). Round m33: the former `belowWrite`
    (the live forms below a give-back's last write; FALSE as stated, crate `AtkF15GB`) is
    removed: F-a1 carries the landed live-viewed IFNH subjects pending (`Env.LandedAtM33`,
    `Env.KillCarry.reorgEndStep`) up to the walk (`Call.Env.pendingRunLanded_m49w3` and `Env.PostWalkStep.walkStepQ_m163B`). Cases:
    * `belowWriteRBAct` (round 54): below a ReservedBorrow-Cyclic write of an activated reserved
      loan (the source loan `RL(true)`), the forms of the dead-viewed borrows. The live-viewed
      ones, and every subject below the write of an `RL(false)`, are proved at the use
      (`Call.Env.ContainerLive.rbCyclicDead_tuD`, `Call.Env.ContainerLive.rbCyclic_tuD`);
    * `mbKeepContainer`: at MB-Keep (`Env.KillCarry.reorgEndStep`), the kept borrow's live form
      when, in the state the step reaches, the borrow lies below a typed container
      (`Env.BelowTypedContainer`). The kill-step case and the `var` case of
      `Env.killStep_or_container` are proved at the use (round 16, `reports/bc3-w1-r16.md`), and
      so is a borrow already dead (`α = none`, from the source clause; round 53, M0 of
      `reports/bc3-inv-mbkeep.md` §3.2) and, given the landed forms of the moving steps
      (`Env.MovingLanded`, the shared residue), one whose `α₀` is not hidden at the phase start
      (O1 along the trace; round 54, M1). Round m239B (W1 of `reports/bc3-wI-m234.md`): M1 is
      proved without `Env.MovingLanded` (`ReorgEnd.o1_mbKeep_m234I`, O1 as a class carry at the
      gate G₁ᵗ), so the row's premise `hM1` is `α₀ ∈ Ω₀.hidden` (was `¬ (α₀ ∉ Ω₀.hidden ∧
      Env.MovingLanded …)`). -/
inductive Env.ResidualLiveOpen (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop → Prop where
  | belowWriteRBAct {Ξ Γs : BC.LftCtx} {Alpha : Finset Lifetime} {F : Finset Lifetime}
      {Ω Ω' : Env} {π_l : Path} {nv : Value} {Ω₀ Ω_b Ω_f : Env} {Ω'_r : BC.Env}
      (k : Nat) {π' : Path} (hΞ : Ξ = Γs.kill Alpha)
      (hinv₀ : Env.SimInvariant D Δ Γs [] Ω₀)
      (hbatch : ShrEnvEnd (Env.hctx (Γs.kill Alpha) Ω₀) Ω₀ Ω_b)
      (hpre : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω_b Ω)
      (hpost : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω Ω_f)
      (hinvf : Env.ReorgInvariant D Δ Γs Alpha Ω'_r Ω_f)
      (hprov : Env.RBCyclicProvM32 D Δ (Env.hctx Ξ Ω) Ω Ω' π_l nv)
      (hact : ∃ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime)
        (τ_f : BC.Ty) (c : Value), nv = .activatedResLoan α τ_p τ_c β τ_f c)
      (hp : π'.pos + Env.outOffset k Ω = π_l.pos) (hq : π'.projs = π_l.projs)
      (hD : D.WellFormed) (hf : Env.CleanupFacts D Δ ((Env.hctx Ξ Ω).extend Ω.hidden []) Ω')
      (hA : Env.AnchorFacts ((Env.hctx Ξ Ω).extend Ω.hidden []) Ω')
      (hX : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) {Φ : Nat → Finset Lifetime}
      (hvf : Env.VarFrozenAt Φ Ω')
      (hpmb : ∀ p ∈ Ω'.bindings, p.2.PmbDeadAll ((Env.hctx Ξ Ω).extend Ω.hidden []))
      (hdisj : Disjoint F (Φ k)) :
      Env.ResidualLiveOpen D Δ
        (∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
          EnvRead (Env.outFrames^[k] Ω') (π' ++ S) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
          ¬ (Env.outFrames^[k] Ω').VisiblePath (π' ++ S) →
          (Env.outFrames^[k] Ω').OutsideCurFrame (π' ++ S) → α₀ ∈ F →
          HasType D Δ ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) ∅ w τ_p)
  | mbKeepContainer {Ξ Γs : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
      {Ω₀ Ω_b Ω_f : Env} {Ω'_r : BC.Env} (hΞ : Ξ = Γs.kill Alpha)
      (hinv₀ : Env.SimInvariant D Δ Γs [] Ω₀)
      (hbatch : ShrEnvEnd (Env.hctx (Γs.kill Alpha) Ω₀) Ω₀ Ω_b)
      (hpre : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω_b Ω)
      (hpost : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω Ω_f)
      (hinvf : Env.ReorgInvariant D Δ Γs Alpha Ω'_r Ω_f)
      {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {v_c : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
      (hd : BC.LftDead (Env.hctx Ξ Ω) α) (hα : α ≠ none) (hl : BC.LftLive (Env.hctx Ξ Ω) α₀)
      (hM1 : α₀ ∈ Ω₀.hidden)
      (hM2 : ¬ (α₀ ∈ Ω₀.hidden ∧ α₀ ∈ Env.prot (Γs.kill Alpha) Ω))
      (hw : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) Ω')
      (k : Nat) {π' : Path} (hp : π'.pos + Env.outOffset k Ω = π.pos) (hq : π'.projs = π.projs)
      (hout : (Env.outFrames^[k] Ω).OutsideCurFrame π') (hnv : ¬ Ω'.VisiblePath π)
      (hbtc : Ω'.BelowTypedContainer π ℓ α₀ none τ_p_0 τ_p v_c) :
      Env.ResidualLiveOpen D Δ (HasType D Δ ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) ∅ v_c τ_p)

/-- A `.bot` child is a forgettability source's content. -/
theorem _root_.BorrowCheck.LLBCA.Value.forgetSourceAt_bot_of_childAt_m44 {v c : Value}
    (h : v.childAt .bot = some c) : v.forgetSourceAt .bot = some c := by
  cases v with
  | bot v? τ =>
      cases v? with
      | none => simp [Value.childAt] at h
      | some u => simpa [Value.childAt, Value.forgetSourceAt] using h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? =>
      cases v? with
      | none => simp [Value.childAt] at h
      | some u => simpa [Value.childAt, Value.forgetSourceAt] using h
  | deadShrBorrow α τ₀ τ v? =>
      cases v? with
      | none => simp [Value.childAt] at h
      | some u => simpa [Value.childAt, Value.forgetSourceAt] using h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr
  | ifThenElse => simp [Value.childAt] at h

/-- A forget-free read path crosses no `.bot` step. -/
theorem _root_.BorrowCheck.LLBCA.Value.ForgetFreeAlong.bot_not_mem_m44 :
    ∀ {P : PathElems} {v r : Value}, Read v P r → v.ForgetFreeAlong P → PathElem.bot ∉ P
  | [], _, _, _, _ => by simp
  | e :: P, v, r, hr, hff => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      obtain ⟨hs, hrest⟩ := hff
      simp only [List.mem_cons, not_or]
      refine ⟨fun he => ?_, Value.ForgetFreeAlong.bot_not_mem_m44 hcr (hrest c hc)⟩
      subst he
      rw [Value.forgetSourceAt_bot_of_childAt_m44 hc] at hs
      cases hs

/-! ### The give-back forms for dead-viewed members, and the classes on the give-back slice
(m221I, `reports/bc3-wI-m221.md` cp. 3.1; ported m223A for the later rounds on residues #10 / #4) -/

/-- Proof-only (m221I, ported m223A): `Env.ContainerKillResidual` for every landed mutable borrow,
    dead-viewed ones included (the premise `α ≠ none` dropped). -/
def Env.ContainerKillResidualN_m221I (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (X : List Lifetime)
    (Φk : Finset Lifetime) (k : Nat) (Ω₁ Ω' : Env) (π' : Path) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w root root' : Value),
    (Env.outFrames^[k] Ω₁).lookup π'.pos = some root →
    (Env.outFrames^[k] Ω').lookup π'.pos = some root' →
    Read root' (π'.projs ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (α₀ ∉ Φk ∨ ∃ a, α = some a ∧ a ∉ Φk) →
    ((∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y d : Value),
        π'.projs ++ S = Q ++ e :: R ∧ Read root' Q y ∧ y.childAt e = some d ∧
        Read d R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∃ name, y = .var name d) ∨
          (Value.PinnedAnchoredAt (Ξ.extend X []) root' Q y ∧ PathElem.bot ∈ Q))) ∨
      (∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y c : Value),
        π'.projs = Q ++ e :: R ∧ Read root Q y ∧ y.childAt e = some c ∧
        ∃ name, y = .var name c)) →
    HasType D Δ ((Ξ.extend X []).killOpt α) ∅ w τ_p

/-- **`Env.killAtView_of_write` without the premise "the landed borrow has a view"** (m221I,
    ported m223A): the premise was only handed to the residual, whose discharge does not use it. -/
theorem Env.killAtViewN_of_write_m221I {Ξ : BC.LftCtx} {X : List Lifetime} {Ω₁ Ω' : Env} {π_w : Path}
    {v_w new : Value} (k : Nat) {π' : Path}
    (hD : D.WellFormed) (hf : Env.CleanupFacts D Δ (Ξ.extend X []) Ω')
    (hX : ∀ a ∈ Ω'.hidden, a ∈ X) (hr : EnvRead Ω₁ π_w v_w) (hw : EnvWrite Ω₁ π_w new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Ξ.extend X []) Α new.toBC v_w.toBC)
    (hp : π'.pos + Env.outOffset k Ω₁ = π_w.pos) (hq : π'.projs = π_w.projs)
    {Φk : Finset Lifetime} (hcase : Env.MovingWrite D Δ Ξ X Ω₁ π_w v_w new)
    (hA : Env.AnchorFacts (Ξ.extend X []) Ω')
    (hkill : Env.ContainerKillResidualN_m221I D Δ Ξ X Φk k Ω₁ Ω' π')
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hx : EnvRead (Env.outFrames^[k] Ω') (π' ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hout : (Env.outFrames^[k] Ω').OutsideCurFrame (π' ++ S))
    (htr : α₀ ∉ Φk ∨ ∃ a, α = some a ∧ a ∉ Φk) :
    HasType D Δ ((Ξ.extend X []).killOpt α) ∅ w τ_p := by
  obtain ⟨hwfb, hanon, hancb, Γv, hval⟩ := hf
  obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k hp hq
  obtain ⟨root, hl, hrd⟩ : ∃ root, (Env.outFrames^[k] Ω₁).lookup π'.pos = some root ∧
      Read root π'.projs v_w := by
    cases hr' with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨root₀, root', hl₀, hwr, hE⟩ : ∃ root₀ root',
      (Env.outFrames^[k] Ω₁).lookup π'.pos = some root₀ ∧ Write root₀ π'.projs new root' ∧
      Env.outFrames^[k] Ω' = (Env.outFrames^[k] Ω₁).update π'.pos root' := by
    cases hw' with
    | base hl₀ hwr hE => exact ⟨_, _, hl₀, hwr, hE⟩
  have h₀ : root₀ = root := Option.some.inj (hl₀.symm.trans hl)
  subst root₀
  obtain ⟨⟨b, r⟩, hget, hrb⟩ := Option.map_eq_some_iff.mp hl
  change r = root at hrb
  rw [hrb] at hget
  have hget' : (Env.outFrames^[k] Ω').bindings[π'.pos]? = some (b, root') := by
    rw [hE, Env.bindings_update _ _ _ hget, List.getElem?_set_self
      (List.getElem?_eq_some_iff.mp hget).1]
  have hmem' : (b, root') ∈ Ω'.bindings :=
    Env.mem_bindings_of_mem_iterate_outFrames k (List.mem_of_getElem? hget')
  have hrr : Read root' (π'.projs ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hx with
    | base hl' hrd' =>
        have h' : (Env.outFrames^[k] Ω').lookup π'.pos = some root' := by
          simp [Env.lookup, hget']
        obtain rfl := Option.some.inj (hl'.symm.trans h')
        exact hrd'
  have hwf' := hwfb _ hmem'
  have hval' := hval _ hmem'
  have hanc' := hancb _ hmem'
  have hlive' : ∀ η ∈ root'.hidden, η ∈ (Ξ.extend X []).live := fun η hη =>
    (BC.LftCtx.extend_nil_live _ _ η).2 (Or.inr (hX η (List.mem_flatMap.mpr ⟨_, hmem', hη⟩)))
  /- From a forgettable node on the path, the kill-step at the current lifetime, or the borrow
     lies below a var payload or below a pinned anchored fold with a bottom above it. -/
  have hfrom : ∀ {A B : PathElems} {t : Value} {Α : BC.LftSet} {inside : Bool},
      A ++ B = π'.projs ++ S → Read root' A t → Forgettable D Δ (Ξ.extend X []) Α inside t →
      Read t B (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      HasType D Δ ((Ξ.extend X []).killOpt α) ∅ w τ_p ∨
        ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y d : Value),
          π'.projs ++ S = Q ++ e :: R ∧ Read root' Q y ∧ y.childAt e = some d ∧
          Read d R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
          ((∃ name, y = .var name d) ∨
            (Value.PinnedAnchoredAt (Ξ.extend X []) root' Q y ∧ PathElem.bot ∈ Q)) := by
    intro A B t Α inside hAB hAt hft hB
    obtain ⟨hac, hcont⟩ := hA _ hmem'
    rcases Forgettable.killStep_or_pinnedAnchored hD hwf' hlive' hac hcont hAt
        (.inl ⟨_, _, hft⟩) hB with
      hk | ⟨Q, e, R', y, d, hP, hQ, hyd, hdR, hb⟩
    · exact .inl hk
    refine .inr ⟨Q, e, R', y, d, by rw [← hAB, hP], hQ, hyd, hdR, hb.imp_right fun hpin => ⟨hpin, ?_⟩⟩
    /- outside bottoms, the fold anchors are dead (`hidden_wf_end`), and a pinned anchored fold's
       anchor is live -/
    by_contra hbot
    obtain ⟨T, n, cons, αs, τs, υs, ηs, z, φ, rfl, hz, -⟩ := hpin
    have hdead := (hanc'.read hbot hQ).1
    exact BC.LftDead.not_live hdead hz
  have hcore : HasType D Δ ((Ξ.extend X []).killOpt α) ∅ w τ_p ∨
      (∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y d : Value),
        π'.projs ++ S = Q ++ e :: R ∧ Read root' Q y ∧ y.childAt e = some d ∧
        Read d R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∃ name, y = .var name d) ∨
          (Value.PinnedAnchoredAt (Ξ.extend X []) root' Q y ∧ PathElem.bot ∈ Q))) ∨
      (∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y c : Value),
        π'.projs = Q ++ e :: R ∧ Read root Q y ∧ y.childAt e = some c ∧
        ∃ name, y = .var name c) := by
    cases b with
    | anon =>
        have h₀ := hfrom (A := []) rfl (.base rfl rfl) (hanon hmem' rfl) hrr
        exact h₀.imp_right Or.inl
    | named x => ?_
    have hcur : (Env.outFrames^[k] Ω₁).curFrame.bindings.length ≤ π'.pos := by
      have h₁ : (Env.outFrames^[k] Ω').curFrame.bindings.length ≤ π'.pos := hout
      rw [hE, Env.curFrame_bindings_length_update] at h₁
      exact h₁
    have hm₁ : (BC.Binder.named x, root) ∈ Ω₁.outFrames.bindings :=
      Env.mem_outFrames_of_iterate k (Env.mem_outFrames_of_ge hcur hget)
    rcases Read.forgetFree_cover hrd with hff | ⟨Q₁, e₁, R₁, z, s, hP, hz, hzs, -⟩
    swap
    · -- a forgettability source above the loan
      rw [hP] at hwr
      obtain ⟨z₀, z', hz₀, hwz, hwroot⟩ := Write.split hwr
      obtain rfl : z₀ = z := Read.det hz₀ hz
      obtain ⟨s', hzs', -⟩ := Write.forgetSourceAt_cons hwz hzs
      have hrz' : Read root' Q₁ z' := hwroot.readback
      obtain ⟨Α', inside, hfs⟩ := (hwf'.read_at hrz' hD).forgetSource hzs'
      have hA : Read root' (Q₁ ++ [e₁]) s' :=
        hrz'.append (Read.cons_iff.mpr ⟨s', Value.childAt_of_forgetSourceAt hzs', .base rfl rfl⟩)
      have hAB : (Q₁ ++ [e₁]) ++ (R₁ ++ S) = π'.projs ++ S := by rw [hP]; simp
      obtain ⟨m, hm, hmB⟩ := Read.split (hAB ▸ hrr)
      obtain rfl := Read.det hm hA
      exact (hfrom hAB hA hfs hmB).imp_right Or.inl
    rcases hcase with hgb | hsrc
    swap
    · -- the written value's mutable borrows lie below its forgettability sources
      have hnew : Read root' π'.projs new := hwr.readback
      obtain ⟨m, hm, hmS⟩ := Read.split hrr
      obtain rfl := Read.det hm hnew
      rcases Read.forgetFree_cover hmS with hff | ⟨Q₁, e₁, R₁, z, s, hP, hz, hzs, -⟩
      · exact absurd hff (hsrc S ℓ α₀ α τ_p_0 τ_p w hmS)
      have hrz : Read root' (π'.projs ++ Q₁) z := hnew.append hz
      obtain ⟨Α', inside, hfs⟩ := (hwf'.read_at hrz hD).forgetSource hzs
      have hA : Read root' ((π'.projs ++ Q₁) ++ [e₁]) s :=
        hrz.append (Read.cons_iff.mpr ⟨s, Value.childAt_of_forgetSourceAt hzs, .base rfl rfl⟩)
      have hAB : ((π'.projs ++ Q₁) ++ [e₁]) ++ R₁ = π'.projs ++ S := by rw [hP]; simp
      obtain ⟨m', hm', hmB⟩ := Read.split (hAB ▸ hrr)
      obtain rfl := Read.det hm' hA
      exact (hfrom hAB hA hfs hmB).imp_right Or.inl
    obtain ⟨hn, horc, hob⟩ := hgb
    obtain ⟨hnvis, hdy⟩ := hob x root hm₁ (hq ▸ hrd)
    rcases Read.visibleAlong_cover' hrd with hvis | ⟨Q, e, R0, y, c₀, hP, hQv, hQ, hyc, hyv, hR0⟩
    · exact absurd (hq ▸ hvis) hnvis
    have hffy : y.ForgetFreeAlong (e :: R0) := by
      rw [hP] at hff
      exact hff.right_of_read hQ
    by_cases hcc : y.IsContentContainer
    swap
    · -- the loan lies below a var payload
      exact .inr (.inr ⟨Q, e, R0, y, c₀, hP, hQ, hyc,
        (Value.forgetFree_visibleBlocked hyc hyv hffy.1).resolve_right hcc⟩)
    -- the loan lies below a PMB/CMB/folded container: its cover
    have hdy' : (∃ a ∈ v_w.hardInitLfts, a ∉ Ξ.frozen ∧ a ∉ X) ∨
        v_w.EscapedAt root (Q ++ e :: R0) := by
      rw [← hP, hq]
      exact hdy
    have hff' : root.ForgetFreeAlong (Q ++ e :: R0) := by rw [← hP]; exact hff
    obtain ⟨R₁, R₂, w₀, hR0eq, hw₀, Α, inside, hbf⟩ :=
      horc x root Q e R0 y c₀ v_w hm₁ hQv hQ hcc hyc hR0 hff' hn hdy'
    have hA0 : Read root (Q ++ e :: R₁) w₀ := hQ.append (Read.cons_iff.mpr ⟨c₀, hyc, hw₀⟩)
    have hPA : π'.projs = (Q ++ e :: R₁) ++ R₂ := by rw [hP, hR0eq]; simp
    rw [hPA] at hwr hrd
    obtain ⟨wa, w₀', hwa, hwt, hwroot⟩ := Write.split hwr
    obtain rfl : wa = w₀ := Read.det hwa hA0
    have hrw' : Read root' (Q ++ e :: R₁) w₀' := hwroot.readback
    obtain ⟨m, hm, hR2⟩ := Read.split hrd
    obtain rfl := Read.det hm hA0
    have hbt : BC.Forgettable D Δ.toBC (Ξ.extend X []) Α true w₀'.toBC := by
      have h' := BC.Forgettable.subtype (Write.subtype_back_le hwt hR2 hsub Α) hbf
      cases inside
      · exact h'.inside_true
      · exact h'
    have he : e ≠ .bot := Value.IsContentContainer.childAt_ne_bot hcc hyc
    have hbot : PathElem.bot ∉ Q ++ e :: R₁ := by
      have hc₀ : c₀.ForgetFreeAlong R₁ := by
        have h₁ := hffy.2 c₀ hyc
        rw [hR0eq] at h₁
        exact h₁.left_of_append
      simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨hQv.bot_not_mem, Ne.symm he, hc₀.bot_not_mem hw₀⟩
    have hwf₀ := hwf'.read_at hrw' hD
    have hHL : w₀'.HiddenLive (Ξ.extend X []) := fun η hη => hlive' η (hrw'.hidden_subset η hη)
    have hAD : w₀'.AnchorsDead (Ξ.extend X []) := hanc'.read hbot hrw'
    have hft := transportForgettableBackward hD hwf₀ (hval'.read hrw') rfl
      hbt.change_alpha_inside hHL hAD
    have hAB : (Q ++ e :: R₁) ++ (R₂ ++ S) = π'.projs ++ S := by rw [hPA]; simp
    obtain ⟨m', hm', hmB⟩ := Read.split (hAB ▸ hrr)
    obtain rfl := Read.det hm' hrw'
    exact (hfrom hAB hrw' hft hmB).imp_right Or.inl
  have hl' : (Env.outFrames^[k] Ω').lookup π'.pos = some root' := by simp [Env.lookup, hget']
  exact hcore.elim id (hkill S ℓ α₀ α τ_p_0 τ_p w root root' hl hl' hrr htr)

/-- The give-back forms for every landed mutable borrow, dead-viewed ones included: the form is
    the kill-step at the view, i.e. the LIVE form when the view is `∅`. -/
def _root_.BorrowCheck.LLBCA.Env.GiveBackFormsN_m221I (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Ξ : BC.LftCtx} {Ω₁ t : Env} {π_w : Path} {v_w new : Value},
    Env.StateFactsM21 D Δ Ξ t → EnvRead Ω₁ π_w v_w → EnvWrite Ω₁ π_w new t →
    (∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC v_w.toBC) →
    (∀ ℓ α₀ α τ_p_0 τ_p w, v_w ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Env.OuterRevealedCoveredAt D Δ Ξ t.hidden Ξ Ω₁ →
    (∀ x root, (BC.Binder.named x, root) ∈ Ω₁.outFrames.bindings → Read root π_w.projs v_w →
      ¬ root.VisibleAlong π_w.projs ∧
        ((∃ a ∈ v_w.hardInitLfts, a ∉ Ξ.frozen ∧ a ∉ t.hidden) ∨ v_w.EscapedAt root π_w.projs)) →
    t.OutsideCurFrame π_w →
    ∀ {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {w : Value},
      Read new S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (α₀ ∉ Ξ.frozen ∨ ∃ a, α = some a ∧ a ∉ Ξ.frozen) →
      HasType D Δ (Ξ.killOpt α) ∅ w τ_p

/-- **The give-back forms, N-form** (m221I, ported m223A): `Env.giveBackForms_m44` for every
    landed mutable borrow, the dead-viewed ones included (the live form at the view `∅`). -/
theorem _root_.BorrowCheck.LLBCA.Env.giveBackFormsN_m221I :
    _root_.BorrowCheck.LLBCA.Env.GiveBackFormsN_m221I D Δ := by
  intro Ξ Ω₁ t π_w v_w new hst hr hw hsub hn horc hob hout S ℓ α₀ a τ_p_0 τ_p w hS htr
  obtain ⟨hwf, hanon, hid, ⟨Γ₀, A₀, Ω_r, heq, hri⟩, -⟩ := hst
  have hD : D.WellFormed := hwf.declsWf
  have hext : Ξ.extend t.hidden [] = Ξ := BC.LftCtx.extend_nil_of_live fun x hx => by
    rw [← hid]
    exact (Env.hctx_live_mem_iff Ξ t x).2 (.inr hx)
  have hf : Env.CleanupFacts D Δ (Ξ.extend t.hidden []) t := by
    rw [hext, heq]
    exact ⟨fun p hp => hri.wellFormed.bindingsWf p hp, hri.anonDroppable,
      fun p hp => Value.AnchorsDead.hctx_iff_hctx.mp (hri.hiddenWf.2.2.2.1 p.1 p.2 hp), _,
      hri.allValid⟩
  have hA : Env.AnchorFacts (Ξ.extend t.hidden []) t := by
    rw [hext]
    intro p hp
    refine ⟨?_, ?_⟩
    · rw [← hid]
      exact Env.anchorClosed_of_mem (b := p.1) hp
    · rw [heq]
      exact hri.hiddenWf.2.2.2.2 p.1 p.2 hp
  have hfz : Γ₀.frozen ⊆ Ξ.frozen := fun x hx => by
    rw [heq]
    exact Env.frozen_subset_hctx _ t (by rw [hri.group.killSet_frozen]; exact hx)
  /- a mutable borrow below a `var` payload of the target is frozen -/
  have hvarF : ∀ {P : PathElems} {b : BC.Binder} {root : Value} {ℓ' : LoanId} {β₀ : Lifetime}
      {β : Option Lifetime} {σ₀ σ : BC.Ty} {w' : Value}, (b, root) ∈ t.bindings →
      Read root P (.mutBorrow ℓ' β₀ β σ₀ σ w') → PathElem.var ∈ P →
      β₀ ∈ Ξ.frozen ∧ ∀ c, β = some c → c ∈ Ξ.frozen := by
    intro P b root ℓ' β₀ β σ₀ σ w' hm hrd hv
    obtain ⟨Q, R, name, pl, hQ, hR, -⟩ := hrd.var_ancestor hv
    have hfr := (hri.varFrozen _ hm hQ).read hR
    simp only [Value.Frozen] at hfr
    refine ⟨hfz hfr.1, fun c hc => ?_⟩
    subst hc
    exact hfz hfr.2.1
  have htrack : ∀ {β₀ : Lifetime} {β : Option Lifetime},
      (β₀ ∉ Ξ.frozen ∨ ∃ c, β = some c ∧ c ∉ Ξ.frozen) →
      ¬ (β₀ ∈ Ξ.frozen ∧ ∀ c, β = some c → c ∈ Ξ.frozen) := by
    rintro β₀ β (h | ⟨c, rfl, h⟩) ⟨h₁, h₂⟩
    · exact h h₁
    · exact h (h₂ c rfl)
  have hkill : Env.ContainerKillResidualN_m221I D Δ Ξ t.hidden Ξ.frozen 0 Ω₁ t π_w := by
    intro S' ℓ' β₀ β σ₀ σ w' root root' hl hl' hrr htr' hcase
    have hl'' : t.lookup π_w.pos = some root' := hl'
    obtain ⟨⟨b, r⟩, hget, hrb⟩ := Option.map_eq_some_iff.mp hl''
    change r = root' at hrb
    subst hrb
    have hm : (b, r) ∈ t.bindings := List.mem_of_getElem? hget
    rcases hcase with ⟨Q, e, R, y, d, hP, hy, hyd, hdR, ⟨name, rfl⟩ | ⟨-, hbot⟩⟩ |
        ⟨Q, e, R, y, c, hP, -, hyc, name, rfl⟩
    · exfalso
      cases e with
      | var =>
          refine htrack htr' (hvarF hm hrr ?_)
          rw [hP]
          simp
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyd
    · have hre : EnvRead t ⟨π_w.pos, π_w.projs ++ S'⟩ (.mutBorrow ℓ' β₀ β σ₀ σ w') :=
        .base (by simp [Env.lookup, hget]) hrr
      by_cases hfr : t.ForgetRouteM40 ⟨π_w.pos, π_w.projs ++ S'⟩
      · have hanon' : Env.AnonDroppable D Δ (Env.hctx Ξ t) t := by
          rw [hid]
          exact hanon
        have hk := Env.ForgetRouteM40.mutBorrow_kill hwf hanon' hfr hre
        rw [hid] at hk
        rw [hext]
        exact hk
      · exfalso
        rcases Env.offForgetRoute_shape_m42 hre hfr with hv | ⟨y', root'', hb', hff⟩
        · exact htrack htr' (hvarF hm hrr hv)
        · rw [hget] at hb'
          cases hb'
          refine Value.ForgetFreeAlong.bot_not_mem_m44 hrr hff ?_
          rw [hP]
          simp [hbot]
    · exfalso
      cases e with
      | var =>
          refine htrack htr' (hvarF hm hrr ?_)
          simp [hP]
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyc
  have hx : EnvRead (Env.outFrames^[0] t) (π_w ++ S) (.mutBorrow ℓ α₀ a τ_p_0 τ_p w) :=
    EnvRead.append (EnvWrite.read_written hw) hS
  have hk := Env.killAtViewN_of_write_m221I (Φk := Ξ.frozen) 0 hD hf (fun x hx => hx) hr hw
    (fun Α => by rw [hext]; exact hsub Α) rfl rfl
    (.inl ⟨hn, by rw [hext]; exact horc, hob⟩) hA hkill hx hout htr
  rw [hext] at hk
  exact hk

/-- **The give-back forms** (m44): `Env.GiveBackFormsM44` holds. m231B: in its N-form (every landed
    mutable borrow, the dead-viewed ones included) it is m221I's `Env.GiveBackFormsN_m221I`, proved by
    `Env.giveBackFormsN_m221I` (`Env.killAtViewN_of_write_m221I` at depth `0` in the phase context;
    the former proof by `Env.killAtView_of_write` asked a view). -/
theorem _root_.BorrowCheck.LLBCA.Env.giveBackForms_m44 : Env.GiveBackFormsM44 D Δ :=
  Env.giveBackFormsN_m221I

/-- **The forms on the covered slots and at the covered give-backs** (m44): `Env.SlotFormsM10`. -/
theorem _root_.BorrowCheck.LLBCA.Env.slotForms_m44 : Env.SlotFormsM10 D Δ :=
  ⟨Env.orcSourceSlotForms_m10.1, Env.orcSourceSlotForms_m10.2, Env.giveBackForms_m44⟩

/-- **`Env.MovingLanded` from its rest alone** (round m34): the K4 slice of the two give-backs
    into a mutable loan has its kill-forms from the `Read` form of E1 (`Env.k4_landedKillForm_read`,
    proved), with the fold anchors dead in `Ξ` from the step source's phase witness
    (`Env.MovingCtx`). It replaces `Env.MovingLanded.of_rest`, whose E1 as stated
    (`Env.OuterNonFrozenLoanUnderCover`) is FALSE (crate NHL2). -/
theorem _root_.BorrowCheck.LLBCA.Env.MovingLanded.of_rest_m34 {Δ : TyVarCtx} {K Ξ : BC.LftCtx}
    {X : List Lifetime} (hR : Env.MovingLandedRest D Δ K Ξ X) :
    Env.MovingLanded D Δ K Ξ X := by
  have hk4 : ∀ {s : Env} {π_l : Path} {vis_l : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
      {α'_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty},
      Env.MovingCtx D Δ K Ξ X s → EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
      BC.LftDead Ξ (some α₀) → ∀ {Α_l : BC.LftSet} {Λ : Finset LoanId} {v_c v_f : Value},
      subtypedValSequence D Δ Ξ Α_l Λ v_c (τ_f :: τs) v_f → ∀ {S : PathElems},
      Env.K4Slice D Δ s π_l vis_l α₀ v_f S → ∀ {ℓ' : LoanId} {β₀ : Lifetime}
      {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value},
      Read (if vis_l then .fakeMutLoan α'_l v_f else v_f) S (.mutBorrow ℓ' β₀ β σ_0 σ w) →
      HasType D Δ (Ξ.killOpt β) ∅ w σ := by
    intro s π_l vis_l ℓ α₀ α_l α'_l τ_f τs hc hrl hdead Α_l Λ v_c v_f hseq S hP ℓ' β₀ β σ_0 σ w
      hrS
    obtain ⟨hwfs, ⟨Γ₁, A₁, Ω₁, heq, hri₁⟩, -, horc, hW⟩ := hc
    have hanc : ∀ b v, (b, v) ∈ s.bindings → v.AnchorsDead Ξ := by
      intro b v hm
      rw [heq]
      exact hri₁.hiddenWf.2.2.2.1 b v hm
    obtain ⟨x, root, RE, Γ₀, A₀, Ω_r, hb, hout, hff, hnv, -, hvf, -, hα₀f, rfl, hRE⟩ := hP
    have hrE : Read v_f RE (.mutBorrow ℓ' β₀ β σ_0 σ w) := by
      cases vis_l with
      | true =>
          simp only [↓reduceIte, List.singleton_append] at hrS
          obtain ⟨c, hc', hrc⟩ := Read.cons_iff.mp hrS
          simp only [Value.childAt, Option.some.injEq] at hc'
          subst hc'
          exact hrc
      | false => simpa using hrS
    exact Env.k4_landedKillForm_read hwfs.declsWf horc hW hwfs hanc hvf hb hout hff hnv hrl hα₀f
      hdead hseq hRE hrE
  refine { hR with mutBorrowKill := ?_, pinnedMutBorrowKill := ?_ }
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l hc hf hrb hrl hdisj
      hα₀ hα' hw₁ hseq hw₂ S ℓ' β₀ a σ_0 σ w hrS hvis hout hX hfz
    by_cases hP : Env.K4Slice D Δ s π_l vis_l α₀ v_f S
    · exact hk4 hc hrl hα₀ hseq hP hrS
    · exact hR.mutBorrowKill hc hf hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ S ℓ' β₀ a σ_0 σ w hP hrS
        hvis hout hX hfz
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l hc hf hrb hrl
      hdisj hα₀ hα' hw₁ hseq hw₂ S ℓ' β₀ a σ_0 σ w hrS hvis hout hX hfz
    by_cases hP : Env.K4Slice D Δ s π_l vis_l α₀ v_f S
    · exact hk4 hc hrl hα₀ hseq hP hrS
    · exact hR.pinnedMutBorrowKill hc hf hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ S ℓ' β₀ a σ_0 σ w hP
        hrS hvis hout hX hfz

/-- Proof-only (round m31): **the open live forms of the cover route left after the MB-Keep
    dispatch** (`Env.CallerContainerBelow.residual_rest_TODO`): `Env.ResidualLiveOpen`'s
    (round m32: `belowWriteRBAct` is closed, `Env.deadBelowSource_m32`; round m33: `belowWrite`
    is removed, F-a1), `mbKeepContainer` narrowed to
    `mbKeepExempt` — the kept borrow's `α₀` is not hidden at the phase start (M1 without the
    shared `Env.MovingLanded`), or it is hidden, not protected after the kill (not M2), and the
    TC-K lemma of its class does not apply because the borrow is inside a folded value hiding
    `α₀` or a lifetime of its chain (M5: unprotected at the phase start, `ReorgEnd.tcK_mbKeep`'s
    exemption; protection lost, `ReorgEnd.tcK_mbKeepLost_oft`'s); round m32: off the positions of
    `Env.FormedAtM21` of the step's source (`hnfr`); round m34: M1 only when `Env.MovingLandedRest`
    fails (K4 is proved, `Env.MovingLanded.of_rest_m34`) and either `α₀` is frozen or Route K's
    moving rest fails (a non-frozen non-hidden `α₀` is Route K's class, carried by
    `ReorgEnd.startClassFormsRest_run_m21`); round m41: M5 only when its class's carry
    (`ReorgEnd.KSClassM41`, no fold exemption) fails — its phase-start entry inside the folds
    hiding the chain (`ReorgEnd.EntryIFHCM41`) or its moving rest. Round m107B (alternative F′,
    `reports/bc3-wB-m107.md`): `fks_view_all` is no longer read; M5's class is restricted to a
    view that is not frozen (`ReorgEnd.KSClassM41F_m107B`, which holds the kept borrow: its view is
    dead in the phase context; its entry off the chain folds is F′'s outer half), so the row asks
    the failure of that narrower class's moving rest (a narrower row). Round m114D (conjunct swap
    to F‴ₕ, `reports/bc3-wD-m114.md`): that entry off the chain folds (F′'s outer half,
    `Env.FksViewOuter_m114D`) is no longer read off the invariant; it is a named conjunct of M5's
    negated carry (next to `ReorgEnd.EntryIFHCM41`), so the row also covers the M5 members at a
    phase start where the outer half fails. Verdict of `residual_rest_TODO`: **UNKNOWN as a whole;
    that slice TRUE-argued, no known member** (consumer OC1 has no witness, crate HVPD rejected by
    `TypeDecl.WfExists`, `reports/bc3-wD-m112.md` cp. 4).
    **Round m239B (W1 of `reports/bc3-wI-m234.md`): row `mbKeepExempt` narrowed to hidden `α₀`.**
    The M1 slice (`α₀` not hidden at the phase start) is a theorem
    (`ReorgEnd.o1_mbKeep_m234I`, `Call/Frame/O1Class239.lean`: O1 carried along the End run as a
    class at the gate G₁ᵗ, no `Env.MovingLanded`), closed where the row is created
    (`Env.CallerContainerBelow.of_write_core`). Premise `hM1` is now `α₀ ∈ Ω₀.hidden`, and `hrest`
    lost its first disjunct (the M1 slice: `¬ Env.MovingLandedRest`, the failed rests at
    `ReorgEnd.KSClassO1M35` / `ReorgEnd.KSClass`); what is left is M5 (the two chain-exempt
    disjuncts). Verdict unchanged on M5: **UNKNOWN as a whole; TRUE-argued, no known member**. -/
inductive Env.ResidualLiveRest (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop → Prop where
  | mbKeepExempt {Ξ Γs : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
      {Ω₀ Ω_b Ω_f : Env} {Ω'_r : BC.Env} (hΞ : Ξ = Γs.kill Alpha)
      (hinv₀ : Env.SimInvariant D Δ Γs [] Ω₀)
      (hbatch : ShrEnvEnd (Env.hctx (Γs.kill Alpha) Ω₀) Ω₀ Ω_b)
      (hpre : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω_b Ω)
      (hpost : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω Ω_f)
      (hinvf : Env.ReorgInvariant D Δ Γs Alpha Ω'_r Ω_f)
      {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {v_c : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
      (hd : BC.LftDead (Env.hctx Ξ Ω) α) (hα : α ≠ none) (hl : BC.LftLive (Env.hctx Ξ Ω) α₀)
      (hM1 : α₀ ∈ Ω₀.hidden)
      (hM2 : ¬ (α₀ ∈ Ω₀.hidden ∧ α₀ ∈ Env.prot (Γs.kill Alpha) Ω))
      (hw : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) Ω')
      (k : Nat) {π' : Path} (hp : π'.pos + Env.outOffset k Ω = π.pos) (hq : π'.projs = π.projs)
      (hout : (Env.outFrames^[k] Ω).OutsideCurFrame π') (hnv : ¬ Ω'.VisiblePath π)
      (hbtc : Ω'.BelowTypedContainer π ℓ α₀ none τ_p_0 τ_p v_c)
      (hrest : (α₀ ∈ Ω₀.hidden ∧ α₀ ∉ Env.prot Γs Ω₀ ∧
          (∃ η ∈ insert α₀ (Env.chain Ω₀ α₀), Ω.InsideFoldedHiding π η) ∧
          ¬ (ReorgEnd.EntryIFHCM41 D Δ Γs Alpha Ω₀ ∧ Env.FksViewOuter_m114D D Δ Γs Ω₀ ∧
            Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (fun _ => False)
              (Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)
                (fun _ π α₀ α => ReorgEnd.KSClassM41F_m107B Γs Ω₀ π α₀ α)
                (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)))
              (fun s => ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s ∧
                Env.PhaseSrcM6 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ∧
                Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s))) ∨
        (α₀ ∈ Ω₀.hidden ∧ α₀ ∈ Env.prot Γs Ω₀ ∧ Ω.InsideFoldedHidingChain π α₀ ∧
          ¬ (ReorgEnd.EntryIFHCM41 D Δ Γs Alpha Ω₀ ∧ Env.FksViewOuter_m114D D Δ Γs Ω₀ ∧
            Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (fun _ => False)
              (Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)
                (fun _ π α₀ α => ReorgEnd.KSClassM41F_m107B Γs Ω₀ π α₀ α)
                (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)))
              (fun s => ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s ∧
                Env.PhaseSrcM6 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ∧
                Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s))))
      (hnfr : ¬ Env.FormedAtM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω π) :
      Env.ResidualLiveRest D Δ (HasType D Δ ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) ∅ v_c τ_p)

/-- A write strictly below a node keeps its head: typed containers and anchored folds stay so,
    read back (round m31). -/
theorem Write.cons_heads_m31 {y₀ n y : Value} {e : PathElem} {R : PathElems}
    (hw : Write y₀ (e :: R) n y) :
    (y.IsTypedContainer → y₀.IsTypedContainer) ∧ (y.IsAnchored → y₀.IsAnchored) := by
  cases hw with
  | base h => cases h
  | _ =>
      subst_vars
      exact ⟨id, id⟩

/-- **The typed container above a written borrow, read back** (round m31; M3's carry,
    `reports/bc3-inv-mbkeep.md` §3.2, attacker claim 12): a write at `π` keeps every strict prefix
    of `π` on the same head, so a typed container above `π` after the write is one before it,
    above the borrow read there. -/
theorem Env.BelowTypedContainer.back_m31 {Ω Ω' : Env} {π : Path} {nv : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) (hw : EnvWrite Ω π nv Ω')
    {α' : Option Lifetime} {w' : Value}
    (h : Ω'.BelowTypedContainer π ℓ α₀ α' τ_p_0 τ_p w') :
    Ω.BelowTypedContainer π ℓ α₀ α τ_p_0 τ_p v_c := by
  obtain ⟨π_y, y, e, c, R, hy, hty, hanc, -, -, hpos, hproj⟩ := h
  have hπ : π = π_y ++ (e :: R) := by
    obtain ⟨p, P⟩ := π
    obtain ⟨q, Q⟩ := π_y
    simp only at hpos hproj
    subst hpos hproj
    rfl
  subst hπ
  obtain ⟨y₀, hy₀, hrest⟩ := EnvRead.split (π₀ := π_y.projs) (π₁ := e :: R) (pos := π_y.pos) hr
  obtain ⟨c₀, hc₀, hR₀⟩ := Read.cons_iff.mp hrest
  have hq : ∀ (e' : PathElem) (S : PathElems), π_y ≠ (π_y ++ (e :: R)) ++ (e' :: S) :=
    fun e' S he => by
      have h' := congrArg (fun p : Path => p.projs.length) he
      simp at h'
  have hheads : (y.IsTypedContainer → y₀.IsTypedContainer) ∧ (y.IsAnchored → y₀.IsAnchored) := by
    rcases EnvWrite.read_cases hw hy with ⟨-, hy'⟩ | ⟨S, hS, -⟩ | ⟨S, hS, -, old, hold, hwo⟩
    · obtain rfl := EnvRead.det hy' hy₀
      exact ⟨id, id⟩
    · exfalso
      have h' := congrArg (fun p : Path => p.projs.length) hS
      simp at h'
    · obtain rfl := EnvRead.det hold hy₀
      have hS' : S = e :: R := by
        have h' := congrArg Path.projs hS
        simp at h'
        exact h'.symm
      subst hS'
      exact Write.cons_heads_m31 hwo
  refine ⟨π_y, y₀, e, c₀, R, hy₀, hheads.1 hty, ?_, hc₀, hR₀, rfl, rfl⟩
  rcases hanc with ha | hvis
  · exact .inl (hheads.2 ha)
  · exact .inr ((hw.visiblePathUpToFolded_iff π_y hq).mp hvis)

/-- The batch of hard shared borrows is a run of `ReorgEnd` steps (FksExit's private
    `ShrEnvEnd.toReorgEnd'`, restated). -/
theorem Env.shrEnvEnd_toReorgEnd_m32 {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : ShrEnvEnd Γ Ω Ω') : ReorgEnd D Δ Γ Ω Ω' := by
  induction h with
  | refl => exact .refl
  | tail _ hlast ih =>
      cases hlast with
      | kill hr hd hw => exact .tail ih (.shrBorrowKill hr hd hw)

/-- A read into a node whose only child is `x`, at `.loan`, which is not the node read (round m32). -/
theorem Read.loanChild_m32 {v x m : Value}
    (hc : ∀ e c, v.childAt e = some c → e = .loan ∧ c = x) (hnm : m ≠ v) {S : PathElems}
    (h : Read v S m) : ∃ S', S = .loan :: S' ∧ Read x S' m := by
  cases S with
  | nil => exact absurd (Read.det h (.base rfl rfl)) hnm
  | cons e S' =>
      obtain ⟨c, hc', hr⟩ := Read.cons_iff.mp h
      obtain ⟨rfl, rfl⟩ := hc _ _ hc'
      exact ⟨S', rfl, hr⟩

theorem Value.childAt_activatedResLoan_m32 {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty}
    {x : Value} : ∀ e c, (Value.activatedResLoan α τ_p τ_c β τ_f x).childAt e = some c →
      e = .loan ∧ c = x := by
  intro e c h
  cases e with
  | loan =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩
  | _ => simp [Value.childAt] at h

theorem Value.childAt_fakeMutLoan_m32 {α : Option Lifetime} {x : Value} :
    ∀ e c, (Value.fakeMutLoan α x).childAt e = some c → e = .loan ∧ c = x := by
  intro e c h
  cases e with
  | loan =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩
  | _ => simp [Value.childAt] at h

theorem Value.childAt_cyclicResLoan_m32 {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {x : Value} :
    ∀ e c, (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs x).childAt e = some c →
      e = .loan ∧ c = x := by
  intro e c h
  cases e with
  | loan =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩
  | _ => simp [Value.childAt] at h

/-- **The dead-viewed subjects below a forgettability source written at a moving site**
    (round m32, `belowWriteRBAct`): at the state `Ω'` reached by a write of `nv` at `π_l`, at depth
    `k`, every mutable borrow with view `∅` read below `nv` lies below the content `c` of a
    forgettability source `src` read in `nv` at `A` (`hall`); the source's local well-formedness
    makes `c` forgettable, so the borrow has its kill-step at `∅`, the live form
    (`Forgettable.killStep_or_pinnedAnchored`), unless it lies below a `var` payload (its `α₀` is
    then caller-frozen, `hvf`, against `hdisj`) or a pinned anchored fold (none: `hpmb`). -/
theorem Env.deadBelowSource_m32 {Ξ : BC.LftCtx} {F : Finset Lifetime} {Ω Ω' : Env}
    {π_l : Path} {old nv : Value} (k : Nat) {π' : Path} (hD : D.WellFormed)
    (hf : Env.CleanupFacts D Δ ((Env.hctx Ξ Ω).extend Ω.hidden []) Ω')
    (hA : Env.AnchorFacts ((Env.hctx Ξ Ω).extend Ω.hidden []) Ω')
    (hX : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) {Φ : Nat → Finset Lifetime}
    (hvf : Env.VarFrozenAt Φ Ω')
    (hpmb : ∀ p ∈ Ω'.bindings, p.2.PmbDeadAll ((Env.hctx Ξ Ω).extend Ω.hidden []))
    (hdisj : Disjoint F (Φ k)) (hl : EnvRead Ω π_l old) (hw : EnvWrite Ω π_l nv Ω')
    (hp : π'.pos + Env.outOffset k Ω = π_l.pos) (hq : π'.projs = π_l.projs)
    {A : PathElems} {src c : Value} (hsA : Read nv A src) (hsrc : src.forgetSourceAt .loan = some c)
    (hall : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read nv S (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) → ∃ S', S = A ++ .loan :: S') :
    ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead (Env.outFrames^[k] Ω') (π' ++ S) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ (Env.outFrames^[k] Ω').VisiblePath (π' ++ S) →
      (Env.outFrames^[k] Ω').OutsideCurFrame (π' ++ S) → α₀ ∈ F →
      HasType D Δ ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) ∅ w τ_p := by
  rintro S ℓ α₀ τ_p_0 τ_p w hx - - hF
  obtain ⟨-, hwk⟩ := EnvWrite.iterate_outFrames_at hl hw k hp hq
  have hrn := hwk.read_written
  obtain ⟨v₁, hv₁, hS⟩ := EnvRead.split (π₀ := π'.projs) (π₁ := S) (pos := π'.pos) hx
  obtain rfl := EnvRead.det hv₁ hrn
  obtain ⟨S', rfl⟩ := hall S ℓ α₀ τ_p_0 τ_p w hS
  obtain ⟨root', hlk, hrd⟩ : ∃ r, (Env.outFrames^[k] Ω').lookup π'.pos = some r ∧
      Read r π'.projs v₁ := by
    cases hrn with
    | base hl' hr' => exact ⟨_, hl', hr'⟩
  obtain ⟨⟨b, r⟩, hget, hrb⟩ := Option.map_eq_some_iff.mp hlk
  change r = root' at hrb
  subst hrb
  have hmem : (b, r) ∈ Ω'.bindings :=
    Env.mem_bindings_of_mem_iterate_outFrames k (List.mem_of_getElem? hget)
  obtain ⟨hwfb, -, -, -⟩ := hf
  have hwf' := hwfb _ hmem
  have hlive' : ∀ η ∈ r.hidden, η ∈ ((Env.hctx Ξ Ω).extend Ω.hidden []).live := fun η hη =>
    (BC.LftCtx.extend_nil_live _ _ η).2 (Or.inr (hX η (List.mem_flatMap.mpr ⟨_, hmem, hη⟩)))
  have hsr : Read r (π'.projs ++ A) src := hrd.append hsA
  obtain ⟨Α', inside, hfs⟩ := (hwf'.read_at hsr hD).forgetSource hsrc
  have hQc : Read r ((π'.projs ++ A) ++ [PathElem.loan]) c :=
    hsr.append (Read.cons_iff.mpr ⟨c, Value.childAt_of_forgetSourceAt hsrc, .base rfl rfl⟩)
  obtain ⟨src', hsrc', hrest⟩ := Read.split hS
  obtain rfl := Read.det hsrc' hsA
  obtain ⟨c', hc', hR⟩ := Read.cons_iff.mp hrest
  rw [Value.childAt_of_forgetSourceAt hsrc] at hc'
  cases hc'
  obtain ⟨hac, hcont⟩ := hA _ hmem
  rcases Forgettable.killStep_or_pinnedAnchored hD hwf' hlive' hac hcont hQc
      (.inl ⟨_, _, hfs⟩) hR with hk | ⟨Q, e, R', y, d, hP, -, hyd, -, hvar | hpin⟩
  · exact HasType.mono (BC.Ctx.Le.extend_thaw (Env.hctx Ξ Ω) Ω.hidden) hk
  · obtain ⟨name, rfl⟩ := hvar
    have he : e = .var := by
      cases e with
      | var => rfl
      | _ => simp [Value.childAt] at hyd
    subst he
    have hfull : Read r (π'.projs ++ (A ++ PathElem.loan :: S'))
        (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := hrd.append hS
    have hvm : PathElem.var ∈ π'.projs ++ (A ++ PathElem.loan :: S') := by
      have heq : π'.projs ++ (A ++ PathElem.loan :: S') =
          ((π'.projs ++ A) ++ [PathElem.loan]) ++ S' := by simp
      rw [heq, hP]
      simp
    exact absurd (hvf.mutBorrow_frozen k hmem hfull hvm).1 (Finset.disjoint_left.mp hdisj hF)
  · exact absurd hpin (hpmb _ hmem).not_pinnedAnchoredAt

/-- TODO(selfref): **the open live forms of the cover route** (`Env.ResidualLiveRest`, round m31; `Env.ResidualLiveOpen`, rounds 3,
    12 and 16, `reports/bc3-w1-r16.md`). Verdicts:
    * `belowWrite` — **removed round m33** (F-a1: the run carries its live-viewed IFNH subjects
      pending, `Env.KillCarryQ`, released by the walk, `Call.Env.pendingRunLanded_m49w3` and `Env.PostWalkStep.walkStepQ_m163B`);
      history (below the last write of a moving End step, with its provenance; round 28,
      `reports/bc3-inv-call.md` §4–§5, `reports/bc3-atk-call.md` claims 12–16). Round 30: the
      dead-viewed borrows of a give-back's landed value are pending (`Pd`), and closed at the
      use by E2 (`Call.Env.LandingSource_oft.hasType` with the endable source of the landed value,
      `Call.Env.LandingSource_oft.of_phase` at the step's source): the evidence descends through
      the LLBCα typing of every node, so below any content `Value.toBC` drops (fold, PMB/CMB,
      VML, `RL(false)`, ARB, ARL, CRL; the `AtkCallBelowScratch` PMB shape included). What is
      left, **UNKNOWN**: (a) a borrow of the landed value with a **live** view `some a` inside a
      folded value not hiding `α₀`, whose live form `w : τ_p` (not killed at `a`) E2 does not
      give (`BCValueEndableSource.killStep_or_live` gives the kill-step at `a` only); (b) the
      ReservedBorrow-Cyclic provenance, which keeps the reserved loan's content (no give-back: the
      subjects were there at the source, a source-time fact is needed). (`var` payloads are
      vacuous: their lifetimes are frozen at every depth.) Round 54
      (`reports/bc3-inv-mbkeep.md` §2.2–§2.3): (a) is FALSE as stated (crate `AtkF15GB`): the
      live-viewed landed subjects are to be pending, discharged after the post-phase walk (w3);
      (b) is now only `belowWriteRBAct` — **closed round m32** (`Env.deadBelowSource_m32`: every
      subject lies below the new cyclic reserved loan, a forgettability source) —, the dead-viewed
      subjects below an activated reserved loan
      (visible at the source when the loan's place is: no carried clause, UNKNOWN);
    * `mbKeepContainer` (MB-Keep, the kept borrow, with a lifetime as view, below a typed
      container in the state reached): **UNKNOWN**, TRUE-argued by the design from O1 (the
      outer-view kill-step at the dying current lifetime). TC-K (`ReorgEnd.tcK_mbKeep`) gives it
      only for an `α₀` hidden at the phase start, unprotected, and not inside a folded value
      hiding its chain. Even then,
      using it here needs the typed container carried back across the write. It also needs the
      folded-hiding exemption, which this use lacks: its `Env.ContainerLive` clause asks for the
      form unconditionally. TC-K says nothing for a non-hidden, protected or exempt `α₀`.
      Rounds 53–54: the view `none` (M0) and, given `Env.MovingLanded`, the non-hidden `α₀` (M1)
      are proved at the use, and (round 55), given P2-K's landed forms (`p2kMoving` of
      `Env.OuterTouchOpen`), the hidden `α₀` protected after the kill (M2,
      `ReorgEnd.tcK_mbKeepProt_oft`); left: the hidden `α₀` unprotected or losing protection
      (M3/M4, TC-K, needs the container carried back to the source) and chain-exempt (M5,
      UNKNOWN). Round m31: M3 and M4 are dispatched (`residual_open_live_TODO`); the row is
      `mbKeepExempt`: M5 and M1 without `Env.MovingLanded` (`reports/bc3-w2-m31.md` §2), off
      `Env.FormedAtM21` (round m32); round m34: M1 narrowed to a frozen `α₀` or Route K's moving
      rest failing (`reports/bc3-w2-m34.md`); round m41: M5 narrowed to M5's class carry failing
      (`ReorgEnd.EntryIFHCM41` or that class's moving rest; `reports/bc3-w2-m41.md`); round m114D:
      M5's entry off the chain folds (`Env.FksViewOuter_m114D`) is a named conjunct of that carry
      (UNKNOWN as a whole; that slice TRUE-argued, no known member). -/
theorem Env.CallerContainerBelow.residual_rest_TODO {P : Prop}
    (h : Env.ResidualLiveRest D Δ P) : P := by
  sorry

/-- **The open live forms of the cover route** (`Env.ResidualLiveOpen`), dispatched (round m31,
    `reports/bc3-w2-m31.md` §2): `mbKeepContainer` M3 (`α₀` hidden and unprotected at the phase
    start, not chain-exempt) by `ReorgEnd.tcK_mbKeep`, M4 (protection lost in this End, not inside
    a fold hiding its chain) by `ReorgEnd.tcK_mbKeepLost_oft`, both at the step's source `Ω`
    with the typed container read back across the MB-Keep write
    (`Env.BelowTypedContainer.back_m31`); round m32: `belowWriteRBAct` by
    `Env.deadBelowSource_m32`; the rest is `Env.CallerContainerBelow.residual_rest_TODO`.
    (Name kept for the call sites.) -/
theorem Env.CallerContainerBelow.residual_open_live_TODO {P : Prop}
    (h : Env.ResidualLiveOpen D Δ P) : P := by
  cases h with
  | @belowWriteRBAct Ξ Γs Alpha F Ω Ω' π_l nv Ω₀ Ω_b Ω_f Ω'_r k π' hΞ hinv₀ hbatch hpre hpost
      hinvf hprov hact hp hq hD hf hA hX Φ hvf hpmb hdisj =>
      /- round m32: every subject lies below the new cyclic reserved loan, a forgettability
         source (`Env.deadBelowSource_m32`) -/
      cases hprov with
      | @resBorrowCyclic Pi_b res_l res_b vis ℓ Α_c α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b
          τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c hl hrb hdc hwi hw =>
          cases res_l with
          | false =>
              exfalso
              obtain ⟨_, _, _, _, _, _, he⟩ := hact
              by_cases hb : (vis && β_l.isNone) = true
              · simp [hb] at he
              · simp [hb] at he
          | true =>
              simp only [if_true] at hw
              by_cases hb : (vis && β_l.isNone) = true
              · simp only [hb, if_true] at hw
                refine Env.deadBelowSource_m32 k hD hf hA hX hvf hpmb hdisj hl hw hp hq
                  (A := [.loan, .loan])
                  (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩⟩) rfl ?_
                intro S ℓ' a₀ p₀ p w hS
                obtain ⟨S₁, rfl, h₁⟩ := Read.loanChild_m32 Value.childAt_activatedResLoan_m32
                  (by simp) hS
                obtain ⟨S₂, rfl, h₂⟩ := Read.loanChild_m32 Value.childAt_fakeMutLoan_m32
                  (by simp) h₁
                obtain ⟨S₃, rfl, -⟩ := Read.loanChild_m32 Value.childAt_cyclicResLoan_m32
                  (by simp) h₂
                exact ⟨S₃, rfl⟩
              · simp only [hb, Bool.false_eq_true, if_false] at hw
                refine Env.deadBelowSource_m32 k hD hf hA hX hvf hpmb hdisj hl hw hp hq
                  (A := [.loan]) (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩) rfl ?_
                intro S ℓ' a₀ p₀ p w hS
                obtain ⟨S₁, rfl, h₁⟩ := Read.loanChild_m32 Value.childAt_activatedResLoan_m32
                  (by simp) hS
                obtain ⟨S₂, rfl, -⟩ := Read.loanChild_m32 Value.childAt_cyclicResLoan_m32
                  (by simp) h₁
                exact ⟨S₂, rfl⟩
  | @mbKeepContainer Ξ Γs Alpha Ω Ω' Ω₀ Ω_b Ω_f Ω'_r hΞ hinv₀ hbatch hpre hpost hinvf π ℓ α₀ α
      τ_p_0 τ_p v_c hr hd hα hl hM1 hM2 hw k π' hp hq hout hnv hbtc =>
      have hrest₀ := fun hx hn => Env.CallerContainerBelow.residual_rest_TODO
        (.mbKeepExempt hΞ hinv₀ hbatch hpre hpost hinvf hr hd hα hl hM1 hM2 hw k hp hq hout hnv
          hbtc hx hn)
      obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
      have hle : BC.Ctx.Le (Env.hctx Ξ Ω) ((Env.hctx Ξ Ω).thaw.extend Ω.hidden []) := by
        have h := BC.Ctx.Le.extend_thaw (Env.hctx Ξ Ω) Ω.hidden
        rwa [BC.LftCtx.extend_nil_of_live fun x hx =>
          (Env.hctx_live_mem_iff Ξ Ω x).2 (Or.inr hx)] at h
      have hρ : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := fun e S h => by
        have h' : π.projs.length = (π.projs ++ e :: S).length :=
          congrArg (fun p : Path => p.projs.length) h
        simp at h'
      have hnvΩ : ¬ Ω.VisiblePath π := fun hv => hnv ((hw.visiblePath_iff π hρ).mpr hv)
      have hbtcΩ := Env.BelowTypedContainer.back_m31 hr hw hbtc
      subst hΞ
      /- round m32: a borrow at a position of `Env.FormedAtM21` of the step's source (forget route
         through pinned/cyclic contents, fold seal through loans, type-argument seal) has its
         kill-step at its dying view `a` from the source's state facts, i.e. its live form -/
      by_cases hfr : Env.FormedAtM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω π
      · have htr : ReorgEnd D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω₀ Ω_f :=
          ((Env.shrEnvEnd_toReorgEnd_m32 hbatch).trans hpre.toReorgEnd).trans
            hpost.toReorgEnd
        have hsf := ReorgEnd.Checked.stateFactsM44 hinv₀ hbatch hpre hpost hinvf
        have hk := Env.StateFactsM21.formedKill_m21 hsf hfr hr
        have hKΩ : Env.hctx (Γs.kill Alpha) Ω = Env.hctx (Γs.kill Alpha) Ω₀ :=
          ReorgEnd.hctx_eq (D := D) (Δ := Δ)
            ((Env.shrEnvEnd_toReorgEnd_m32 hbatch).trans hpre.toReorgEnd)
        rw [← hKΩ, BC.LftCtx.kill_eq_of_dead hd] at hk
        exact HasType.mono hle hk
      have hrest := fun hx => hrest₀ hx hfr
      have htrf : ReorgEnd D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω₀ Ω_f :=
        ((Env.shrEnvEnd_toReorgEnd_m32 hbatch).trans hpre.toReorgEnd).trans hpost.toReorgEnd
      have htrΩ : ReorgEnd D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω₀ Ω :=
        (Env.shrEnvEnd_toReorgEnd_m32 hbatch).trans hpre.toReorgEnd
      have hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω_b x →
          ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) x Ω →
          Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) x := fun h₀ hx =>
        ReorgEnd.Checked.stateFactsM44 hinv₀ hbatch h₀ (hx.trans hpost) hinvf
      have houtΩ : Ω.OutsideCurFrame π := by
        unfold Env.OutsideCurFrame
        cases k with
        | zero =>
            simp only [Function.iterate_zero, id, Env.outOffset] at hout hp
            unfold Env.OutsideCurFrame at hout
            omega
        | succ k =>
            simp only [Env.outOffset] at hp
            omega
      have houtΩ₀ : Ω₀.OutsideCurFrame π := by
        have hlen := (Env.ShapeBack.of_reorgEnd htrΩ).2
        unfold Env.OutsideCurFrame at houtΩ ⊢
        omega
      have hKΩ : Env.hctx (Γs.kill Alpha) Ω = Env.hctx (Γs.kill Alpha) Ω₀ :=
        ReorgEnd.hctx_eq (D := D) (Δ := Δ) htrΩ
      by_cases hh : α₀ ∈ Ω₀.hidden
      · /- round m41: M5's in-run part. A hidden-`α₀` outer borrow whose (dying) view is not `α₀`
           (`α₀` is live) is in M5's class (round m107B: at a non-frozen view,
           `ReorgEnd.KSClassM41F_m107B`, entered from F′; no fold exemption), carried
           along the run from its phase-start entry (F′'s outer half, and `ReorgEnd.EntryIFHCM41`
           inside the folds hiding the chain) given the class's moving rest -/
        by_cases hM5 : ReorgEnd.EntryIFHCM41 D Δ Γs Alpha Ω₀ ∧ Env.FksViewOuter_m114D D Δ Γs Ω₀ ∧
            Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (fun _ => False)
              (Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)
                (fun _ π α₀ α => ReorgEnd.KSClassM41F_m107B Γs Ω₀ π α₀ α)
                (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)))
              (fun s => ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s ∧
                Env.PhaseSrcM6 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ∧
                Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s)
        · have hne : a ≠ α₀ := fun he => by
            subst he
            exact hd.not_live hl
          have hk := ReorgEnd.startClassFormsRest_run_m35
            (C := fun π α₀ α => ReorgEnd.KSClassM41F_m107B Γs Ω₀ π α₀ α) hinv₀ hinvf.group hbatch
            hpre hF (fun _ _ _ h => by obtain ⟨-, -, b, hb, -⟩ := h; cases hb)
            (ReorgEnd.ksClassM41F_entry_m107B hinv₀ hM5.1 hM5.2.1)
            Env.slotForms_m44 hM5.2.2
            π ℓ α₀ (some a) τ_p_0 τ_p v_c hr (.inl hnvΩ)
            ⟨houtΩ₀, hh, a, rfl, hne, ReorgEnd.dead_not_frozen_m107B hinvf.group hd⟩
          rw [← hKΩ, BC.LftCtx.kill_eq_of_dead hd] at hk
          exact HasType.mono hle hk
        have hnp : α₀ ∉ Env.prot (Γs.kill Alpha) Ω := fun hp' => hM2 ⟨hh, hp'⟩
        by_cases hp₀ : α₀ ∈ Env.prot Γs Ω₀
        · by_cases hc : Ω.InsideFoldedHidingChain π α₀
          · exact hrest (.inr ⟨hh, hp₀, hc, hM5⟩)
          · exact HasType.mono hle (ReorgEnd.tcK_mbKeepLost_oft hinv₀ hbatch hpre hpost hinvf hr
              hnvΩ hbtcΩ hh hp₀ hnp hc hd)
        · by_cases hc : ∃ η ∈ insert α₀ (Env.chain Ω₀ α₀), Ω.InsideFoldedHiding π η
          · exact hrest (.inl ⟨hh, hp₀, hc, hM5⟩)
          · exact HasType.mono hle (ReorgEnd.tcK_mbKeep hinv₀ hbatch hpre hpost hinvf hr hnvΩ
              hbtcΩ hh hp₀ hc hd)
      · /- round m239B: `α₀` not hidden at the phase start (M1) is closed where the row is
           created (`Env.CallerContainerBelow.of_write_core`, by `ReorgEnd.o1_mbKeep_m234I`): the
           row's `hM1` is now `α₀ ∈ Ω₀.hidden` -/
        exact absurd hM1 hh

/-- **The killed residual of the cover route, for the tracked borrows**
    (`reports/bc3-hcs-design-v17.md` R5.2 (c); G-7, `reports/bc3-w1-r3.md`). A mutable borrow below
    a var payload has its initial and current lifetimes in every caller frozen set
    (`Env.VarFrozenAt`), so it is not tracked: the var cases are vacuous, both for a borrow read
    below a var payload and for a loan given back into below one (the moved content then lies
    below the same payload). The anchored case (the PMB residue of G-7) is vacuous too: the
    contents of the pinned mutable borrows of the state reached have dead fold anchors in the run
    context (`hpmb`), so no fold with a live anchor lies below one along a bottom-free path
    (`Value.PmbDeadAll.not_pinnedAnchoredAt`). -/
theorem Env.CallerContainerBelow.residual_killed {Ξ : BC.LftCtx}
    {X : List Lifetime} {Ω₁ Ω' : Env} (k : Nat) {π' : Path}
    {Φ : Nat → Finset Lifetime} (hvf : Env.VarFrozenAt Φ Ω')
    (hpmb : ∀ p ∈ Ω'.bindings, p.2.PmbDeadAll (Ξ.extend X [])) :
    Env.ContainerKillResidual D Δ Ξ X (Φ k) k Ω₁ Ω' π' := by
  intro S ℓ α₀ α τ_p_0 τ_p w root root' hl hl' hrr hα htr hcase
  have hnv : PathElem.var ∉ π'.projs ++ S := fun hm => by
    obtain ⟨⟨b, r⟩, hget, hrb⟩ := Option.map_eq_some_iff.mp hl'
    change r = root' at hrb
    subst hrb
    have hb : (b, r) ∈ Ω'.bindings :=
      Env.mem_bindings_of_mem_iterate_outFrames k (List.mem_of_getElem? hget)
    obtain ⟨h₀, h₁⟩ := hvf.mutBorrow_frozen k hb hrr hm
    rcases htr with h | ⟨a, rfl, h⟩
    · exact h h₀
    · exact h (h₁ a rfl)
  have hvarElem : ∀ {e : PathElem} {name : String} {c d : Value},
      (Value.var name c).childAt e = some d → e = .var := fun {e} _ _ _ h => by
    cases e with
    | var => rfl
    | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  rcases hcase with ⟨Q, e, R, y, d, hQ, hy, hc, hd, hvar | hadt⟩ | ⟨Q, e, R, y, c, hQ, -, hc, hvar⟩
  · obtain ⟨name, rfl⟩ := hvar
    obtain rfl := hvarElem hc
    exact absurd (by rw [hQ]; simp) hnv
  · obtain ⟨⟨b, r⟩, hget, hrb⟩ := Option.map_eq_some_iff.mp hl'
    change r = root' at hrb
    subst hrb
    exact absurd hadt.1 (hpmb (b, r)
      (Env.mem_bindings_of_mem_iterate_outFrames k (List.mem_of_getElem? hget))).not_pinnedAnchoredAt
  · obtain ⟨name, rfl⟩ := hvar
    obtain rfl := hvarElem hc
    exact absurd (by rw [hQ]; simp) hnv

/-- **The clauses below the site of a moving step** (`Env.MovingWrite`), in the state it reaches,
    at depth `k`, up to the residual of
    `Env.CallerContainerBelow.of_write_core` (the killed form, `residual_killed`; the plain live
    form `hlive`, given), for tracked initial lifetimes `F` outside the caller frozen set `Φ k`. -/
theorem Env.CallerContainerBelow.of_write {Ξ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Ω₁ Ω' : Env} {π_w : Path} {v_w new : Value} (k : Nat) {π' : Path}
    (hD : D.WellFormed) (hf : Env.CleanupFacts D Δ (Ξ.extend X []) Ω')
    (hX : ∀ a ∈ Ω'.hidden, a ∈ X) (hr : EnvRead Ω₁ π_w v_w) (hw : EnvWrite Ω₁ π_w new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Ξ.extend X []) Α new.toBC v_w.toBC)
    (hp : π'.pos + Env.outOffset k Ω₁ = π_w.pos) (hq : π'.projs = π_w.projs)
    {Φ : Nat → Finset Lifetime} (hvf : Env.VarFrozenAt Φ Ω') (hdisj : Disjoint F (Φ k))
    (hcase : Env.MovingWrite D Δ Ξ X Ω₁ π_w v_w new) (hA : Env.AnchorFacts (Ξ.extend X []) Ω')
    (hpmb : ∀ p ∈ Ω'.bindings, p.2.PmbDeadAll (Ξ.extend X []))
    (hlive : Env.ContainerLive D Δ Ξ F X (fun _ => False) (Env.outFrames^[k] Ω') π') :
    Env.CallerContainerBelow D Δ Ξ.thaw F X (fun _ => False) (Env.outFrames^[k] Ω') π' :=
  Env.CallerContainerBelow.of_write_core k hD hf hX hr hw hsub hp hq hdisj hcase hA
    (Env.CallerContainerBelow.residual_killed k hvf hpmb) hlive

/-- `Env.CallerContainerBelow.of_write` with a pending predicate (round m33, F-a1): the pending
    live forms of the landed subjects (`Env.LandedAtM33`). -/
theorem Env.CallerContainerBelow.of_writeP {Ξ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Pd : Path → Prop} {Ω₁ Ω' : Env} {π_w : Path} {v_w new : Value} (k : Nat)
    {π' : Path} (hD : D.WellFormed) (hf : Env.CleanupFacts D Δ (Ξ.extend X []) Ω')
    (hX : ∀ a ∈ Ω'.hidden, a ∈ X) (hr : EnvRead Ω₁ π_w v_w) (hw : EnvWrite Ω₁ π_w new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Ξ.extend X []) Α new.toBC v_w.toBC)
    (hp : π'.pos + Env.outOffset k Ω₁ = π_w.pos) (hq : π'.projs = π_w.projs)
    {Φ : Nat → Finset Lifetime} (hvf : Env.VarFrozenAt Φ Ω') (hdisj : Disjoint F (Φ k))
    (hcase : Env.MovingWrite D Δ Ξ X Ω₁ π_w v_w new) (hA : Env.AnchorFacts (Ξ.extend X []) Ω')
    (hpmb : ∀ p ∈ Ω'.bindings, p.2.PmbDeadAll (Ξ.extend X []))
    (hlive : Env.ContainerLive D Δ Ξ F X Pd (Env.outFrames^[k] Ω') π') :
    Env.CallerContainerBelow D Δ Ξ.thaw F X Pd (Env.outFrames^[k] Ω') π' :=
  Env.CallerContainerBelow.of_write_core k hD hf hX hr hw hsub hp hq hdisj hcase hA
    (Env.CallerContainerBelow.residual_killed k hvf hpmb) hlive

/-- The live forms below a moving site are monotone in the pending predicate. -/
theorem Env.ContainerLive.mono_pd {Ξ : BC.LftCtx} {F : Finset Lifetime} {X : List Lifetime}
    {Pd Pd' : Path → Prop} {E : Env} {π : Path} (h : Env.ContainerLive D Δ Ξ F X Pd E π)
    (hPd : ∀ q, Pd q → Pd' q) : Env.ContainerLive D Δ Ξ F X Pd' E π :=
  fun S ℓ α₀ α τ_p_0 τ_p w hx hnv hout hF hfr h₁ h₂ =>
    (h S ℓ α₀ α τ_p_0 τ_p w hx hnv hout hF hfr h₁ h₂).imp_right (hPd _)

/-- **The outer-view clauses below the site of a step's last write** (FKS v2, O3), in the state
    it reaches, at every depth, for the pairs tracked against the caller frozen sets `Φ`: the
    killed form at the current lifetime (`Env.killAtView_of_write`), up to
    `Env.ContainerKillResidual` (`Env.CallerContainerBelow.residual_killed`). -/
theorem Env.KillCarryBelowV.of_write {Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω₁ Ω' : Env}
    {π_w : Path} {v_w new : Value} (hD : D.WellFormed)
    (hf : Env.CleanupFacts D Δ ((Env.hctx Ξ Ω).extend Ω.hidden []) Ω')
    (hX : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) (hr : EnvRead Ω₁ π_w v_w) (hw : EnvWrite Ω₁ π_w new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC ((Env.hctx Ξ Ω).extend Ω.hidden []) Α new.toBC v_w.toBC)
    (hoff : ∀ k, Env.outOffset k Ω₁ = Env.outOffset k Ω) (hvf : Env.VarFrozenAt Φ Ω')
    (hcase : Env.MovingWrite D Δ (Env.hctx Ξ Ω) Ω.hidden Ω₁ π_w v_w new)
    (hA : Env.AnchorFacts ((Env.hctx Ξ Ω).extend Ω.hidden []) Ω')
    (hpmb : ∀ p ∈ Ω'.bindings, p.2.PmbDeadAll ((Env.hctx Ξ Ω).extend Ω.hidden [])) :
    Env.KillCarryBelowV D Δ Φ Ξ Ω Ω' π_w := by
  intro k π' hp hq S ℓ α₀ a τ_p_0 τ_p w hx _ hout htr
  have hp' : π'.pos + Env.outOffset k Ω₁ = π_w.pos := by rw [hoff]; exact hp
  have h := Env.CallerContainerBelow.residual_killed (D := D) (Δ := Δ) (Ω₁ := Ω₁) k (π' := π')
    hvf hpmb
  exact HasType.mono (BC.Ctx.Le.kill (BC.Ctx.Le.extend_thaw _ _) (some a))
    (Env.killAtView_of_write k hD hf hX hr hw hsub hp' hq hcase hA h hx hout (by simp)
      (htr.imp_right fun h => ⟨a, rfl, h⟩))


/-- **`hRKA`'s class** (`ReorgEnd.KSClassAF_m107B`: outer, `α₀` hidden, protected, neither frozen
    nor frozen-reached): EVERY member with a view is in the give-back slice. -/
theorem _root_.BorrowCheck.LLBCA.ReorgEnd.KSClassAF_m107B.gbSlice_m221I {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ s t : Env} {π_w : Path} {nv : Value} {S : PathElems} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω₀) s)
    (ht : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω₀) t)
    (hout : t.OutsideCurFrame π_w)
    (hr : Read nv S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hc : ReorgEnd.KSClassAF_m107B Γ Ω₀ t (π_w ++ S) α₀ (some a)) :
    Env.GBSliceM44 D Δ (Env.hctx (Γ.kill Alpha) Ω₀) s t π_w nv S := by
  obtain ⟨⟨-, -, -, hnf, -⟩, -⟩ := hc
  refine ⟨hs, ht, hout, ℓ, α₀, some a, τ_p_0, τ_p, w, hr, .inl fun hm => hnf ?_⟩
  rcases _root_.BorrowCheck.LLBCA.Env.phaseFrozen_m221I hm with h | h
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ h

/-- **`hRK`'s class** (`ReorgEnd.KSClass`): every member with a view at an OUTER written position
    is in the give-back slice (both disjuncts of the class: `α₀` hidden and unprotected, or outer
    and neither frozen nor hidden). -/
theorem _root_.BorrowCheck.LLBCA.ReorgEnd.KSClass.gbSlice_m221I {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ s t : Env} {π_w : Path} {nv : Value} {S : PathElems} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hhw : Ω₀.hidden.toFinset ∩ Γ.lifetimes = ∅)
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω₀) s)
    (ht : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω₀) t)
    (hout : t.OutsideCurFrame π_w)
    (hr : Read nv S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hc : ReorgEnd.KSClass Γ Ω₀ t (π_w ++ S) α₀ (some a)) :
    Env.GBSliceM44 D Δ (Env.hctx (Γ.kill Alpha) Ω₀) s t π_w nv S := by
  obtain ⟨hcl, -⟩ := hc
  refine ⟨hs, ht, hout, ℓ, α₀, some a, τ_p_0, τ_p, w, hr, .inl fun hm => ?_⟩
  rcases hcl with hh | ⟨-, hn⟩
  · obtain ⟨hhid, hnp⟩ := Finset.mem_sdiff.mp hh
    rcases _root_.BorrowCheck.LLBCA.Env.phaseFrozen_m221I hm with h | h
    · have hx : α₀ ∈ Ω₀.hidden.toFinset ∩ Γ.lifetimes :=
        Finset.mem_inter.mpr ⟨hhid, BC.LftCtx.live_sub_lifetimes _ α₀ (Γ.frozenLive h)⟩
      rw [hhw] at hx
      exact Finset.notMem_empty α₀ hx
    · exact hnp (Env.frz_subset_prot Γ Ω₀ h)
  · rcases _root_.BorrowCheck.LLBCA.Env.phaseFrozen_m221I hm with h | h
    · exact hn (Finset.mem_union_left _ h)
    · exact hn (Finset.mem_union_right _ (Env.frz_subset_hidden Γ Ω₀ h))

/-- **M1's class of row `mbKeepExempt`** (`ReorgEnd.KSClassO1M35`: outer, `α₀` not hidden, a view
    not frozen in `Γ`): a member is in the give-back slice unless its `α₀` is frozen and its view
    hidden. -/
theorem _root_.BorrowCheck.LLBCA.ReorgEnd.KSClassO1M35.gbSlice_m221I {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ s t : Env} {π_w : Path} {nv : Value} {S : PathElems} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω₀) s)
    (ht : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω₀) t)
    (hout : t.OutsideCurFrame π_w)
    (hr : Read nv S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hc : ReorgEnd.KSClassO1M35 Γ Ω₀ (π_w ++ S) α₀ (some a))
    (hcase : α₀ ∉ Γ.frozen ∨ a ∉ Ω₀.hidden.toFinset) :
    Env.GBSliceM44 D Δ (Env.hctx (Γ.kill Alpha) Ω₀) s t π_w nv S := by
  obtain ⟨-, hα₀, a', ha', hnf⟩ := hc
  cases ha'
  refine ⟨hs, ht, hout, ℓ, α₀, some a, τ_p_0, τ_p, w, hr, ?_⟩
  rcases hcase with h₀ | ha
  · refine .inl fun hm => ?_
    rcases _root_.BorrowCheck.LLBCA.Env.phaseFrozen_m221I hm with h | h
    · exact h₀ h
    · exact hα₀ (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω₀ h))
  · refine .inr ⟨a, rfl, fun hm => ?_⟩
    rcases _root_.BorrowCheck.LLBCA.Env.phaseFrozen_m221I hm with h | h
    · exact hnf h
    · exact ha (Env.frz_subset_hidden Γ Ω₀ h)

/-- **M5's class of row `mbKeepExempt`** (`ReorgEnd.KSClassM41F_m107B`: outer, `α₀` hidden, a view
    `a ≠ α₀` not frozen in `Γ`): a member is in the give-back slice unless its `α₀` is
    frozen-reached and its view hidden. -/
theorem _root_.BorrowCheck.LLBCA.ReorgEnd.KSClassM41F_m107B.gbSlice_m221I {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ s t : Env} {π_w : Path} {nv : Value} {S : PathElems} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hhw : Ω₀.hidden.toFinset ∩ Γ.lifetimes = ∅)
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω₀) s)
    (ht : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω₀) t)
    (hout : t.OutsideCurFrame π_w)
    (hr : Read nv S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hc : ReorgEnd.KSClassM41F_m107B Γ Ω₀ (π_w ++ S) α₀ (some a))
    (hcase : α₀ ∉ Env.frz Γ Ω₀ ∨ a ∉ Ω₀.hidden.toFinset) :
    Env.GBSliceM44 D Δ (Env.hctx (Γ.kill Alpha) Ω₀) s t π_w nv S := by
  obtain ⟨-, hα₀, a', ha', -, hnf⟩ := hc
  cases ha'
  refine ⟨hs, ht, hout, ℓ, α₀, some a, τ_p_0, τ_p, w, hr, ?_⟩
  rcases hcase with h₀ | ha
  · refine .inl fun hm => ?_
    rcases _root_.BorrowCheck.LLBCA.Env.phaseFrozen_m221I hm with h | h
    · have hx : α₀ ∈ Ω₀.hidden.toFinset ∩ Γ.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hα₀,
          BC.LftCtx.live_sub_lifetimes _ α₀ (Γ.frozenLive h)⟩
      rw [hhw] at hx
      exact Finset.notMem_empty α₀ hx
    · exact h₀ h
  · refine .inr ⟨a, rfl, fun hm => ?_⟩
    rcases _root_.BorrowCheck.LLBCA.Env.phaseFrozen_m221I hm with h | h
    · exact hnf h
    · exact ha (Env.frz_subset_hidden Γ Ω₀ h)


end BorrowCheck.LLBCA.Call

