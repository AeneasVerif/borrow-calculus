module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.MoveTransport
public import BorrowCheck.BC.Proofs.ForgetInversion
public import BorrowCheck.BC.Proofs.Lifetime

@[expose] public section

/-! Scratch (never imported, never committed): `reports/fold-endable-investigation.md`.
An `endable` premise on Reorg-Subtype-Exists, in its three formulations
(i) `endable(Γ, Ω)`, (ii) `endable(kill(Γ, Α), Ω)`, (iii) `endable(Γ'', Ω')`. -/

namespace BorrowCheck.BC.Tests.FoldEndable

def u32 : Value := .lit (.int .u32)

/-- The kill-step of the bug: `mut_loan κ u32 ≤ u32` is underivable while `κ` is live. -/
theorem loan_not_le_lit {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {κ : Lifetime} (hκ : κ ∈ Γ.live) :
    ¬ Subtype D Δ Γ ∅ (.mutLoan (some κ) u32) u32 := by
  intro h
  have hw : (Value.mutLoan (some κ) u32).WellFormed D Δ := by
    exact .mutLoan (α := some κ) rfl (.lit rfl)
  have htf := h.toTransFree hD hw
  rcases Subtype.isMoveable_inv_mutLoan (α := some κ) htf (by simp [u32]) with hf | ⟨hd, _⟩
  · exact LftDead.not_live (Forgettable.mutLoan_dead (β := some κ) hD hw hf) hκ
  · rcases hd with hd | hd
    · cases hd
    · exact LftDead.not_live hd hκ

/-! ## The bug trace (`reports/verify-bc-unsound.md`, `VerifyBCUnsoundA.lean`) -/

def lh : Lifetime := ⟨"h"⟩
def lk : Lifetime := ⟨"k"⟩
def lr : Lifetime := ⟨"r"⟩

def tS : Value := .adt "S" [] []

/-- `x : &∅ mut (u32 | mut_loan 'k u32)`: BC-dead, with the live loan of `y` in its content. -/
def xDead : Value := .mutBorrow none u32 (.mutLoan (some lk) u32)

/-- `S.C{Box<mut_loan 'h u32>}`. -/
def sC : Value := .cons "S" 0 [] [.box (.mutLoan (some lh) u32)]

/-- `main`'s environment at the fold (input of Reorg-Subtype-Exists, `Α = {'h}`). -/
def Ω₁ : Env := ⟨[("u", .bot (.tuple [])), ("q", .bot (.mutBorrow (some lr) tS tS)), ("s", sC),
  ("y", .mutBorrow (some lk) u32 u32), ("x", xDead),
  ("b", .bot (.box (.mutLoan (some lh) u32))), ("@out", .bot (.tuple []))]⟩

/-- Its output: `s : S`. -/
def Ω₂ : Env := ⟨[("u", .bot (.tuple [])), ("q", .bot (.mutBorrow (some lr) tS tS)), ("s", tS),
  ("y", .mutBorrow (some lk) u32 u32), ("x", xDead),
  ("b", .bot (.box (.mutLoan (some lh) u32))), ("@out", .bot (.tuple []))]⟩

/-- `x`'s clause of `endable` fails in every context where `'k` is live. -/
theorem xDead_not_endable {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    (hk : lk ∈ Γ.live) : ¬ xDead.Endable D Δ Γ := by
  intro h
  cases h with
  | @mutBorrow _ α _ _ he hks _ =>
      simp only [xDead, Value.mutBorrow.injEq] at he
      obtain ⟨hα, rfl, rfl⟩ := he
      revert hα hks
      cases α with
      | none => exact fun _ hks => loan_not_le_lit hD hk (hks LftDead.empty)
      | some a => exact fun hα _ => by simp at hα
  | lit he | var he | tuple he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he
  | resLoan he | box he | bot he | fnPtr he | adtPending he | adt he | cons he | symbolic he
  | ifThenElse he => exact absurd he (by simp [xDead])

theorem env_not_endable {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    (hk : lk ∈ Γ.live) {Ω : Env} (hx : ("x", xDead) ∈ Ω.bindings) : ¬ Endable D Δ Γ Ω :=
  fun h => xDead_not_endable hD hk (h _ hx)

/-- The context of `main` at the fold: `'h`, `'k` live, unconstrained (`VerifyBCUnsoundA`). -/
def Γfold : LftCtx where
  live := {lh, lk}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

/-- The output context `Γ''` of the fold, `Α = {'h}`. -/
def Γfold'' : LftCtx where
  live := {lk}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

theorem lk_live_kill : lk ∈ (Γfold.killSet {lh}).live := by
  simp only [LftCtx.killSet, Finset.mem_filter]
  refine ⟨by simp [Γfold], ?_⟩
  rintro ⟨α, hα, hle⟩
  have hαh : α = lh := by simpa using hα
  subst hαh
  have := LftLe.eq_of_no_outgoing (Γ := Γfold) (α := lk) (by simp [LftLive, Γfold])
    (by simp [Γfold]) hle rfl
  simp [lk, lh] at this

/-- **The premise rejects the bug, in all three formulations.** -/
theorem bug_rejected {D : DeclCtx} (hD : D.WellFormed) (Δ : TyVarCtx) :
    ¬ Endable D Δ Γfold Ω₁ ∧                       -- (i)   input, Γ
    ¬ Endable D Δ (Γfold.killSet {lh}) Ω₁ ∧         -- (ii)  input, kill(Γ, Α)
    ¬ Endable D Δ Γfold'' Ω₂ :=                     -- (iii) output, Γ''
  ⟨env_not_endable hD (by simp [Γfold]) (by simp [Ω₁]),
   env_not_endable hD lk_live_kill (by simp [Ω₁]),
   env_not_endable hD (by simp [Γfold'']) (by simp [Ω₂])⟩

/-! ## `reborrow` (`doc/BC/00-examples.typ`, § Self-referential types)

At `return`, BC forgets `s` by Reorg-Subtype-Exists (ExtSubtype-Bot, ExtForgettable-MutableBorrow
at `'b`, kill-step folding `S` at `Α = {'a}`). Input environment of that step: -/

def la : Lifetime := ⟨"a"⟩
def lb : Lifetime := ⟨"b"⟩

/-- `s1 : &'a mut ([u32] | mut_loan 'b [u32])` (`u32` for `[u32]`). -/
def s1 : Value := .mutBorrow (some la) u32 (.mutLoan (some lb) u32)

def sCr : Value :=
  .cons "S" 0 [] [.box (.mutLoan (some la) u32), s1, .mutBorrow (some la) u32 u32]

def Ωr : Env := ⟨[("s", .mutBorrow (some lb) tS sCr), ("out", .mutBorrow (some lb) u32 u32)]⟩

/-- Output: `s` forgotten. -/
def Ωr' : Env := ⟨[("s", .bot (.mutBorrow (some lb) tS tS)), ("out", .mutBorrow (some lb) u32 u32)]⟩

/-- `'b` frozen (signature), `'a` revealed (live, unconstrained). -/
def Γr : LftCtx where
  live := {lb, la}
  frozen := {lb}
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

def Γr'' : LftCtx where
  live := {lb}
  frozen := {lb}
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

theorem lb_live_kill : lb ∈ (Γr.killSet {la}).live := by
  simp only [LftCtx.killSet, Finset.mem_filter]
  refine ⟨by simp [Γr], ?_⟩
  rintro ⟨α, hα, hle⟩
  have hαa : α = la := by simpa using hα
  subst hαa
  have := LftLe.eq_of_no_outgoing (Γ := Γr) (α := lb) (by simp [LftLive, Γr])
    (by simp [Γr]) hle rfl
  simp [lb, la] at this

theorem la_dead_kill : LftDead (Γr.killSet {la}) (some la) := by
  refine .mem ?_
  simp only [LftCtx.killSet, Finset.mem_filter, not_and, not_not]
  intro _
  exact ⟨la, by simp, .refl rfl⟩

theorem live_not_dead {Γ : LftCtx} {α : Lifetime} (h : α ∈ Γ.live) : ¬ LftDead Γ (some α) :=
  fun hd => LftDead.not_live hd h

theorem u32_endable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} : u32.Endable D Δ Γ := .lit rfl

/-- (i) accepts `reborrow`'s fold: no borrow is dead in `Γ`. -/
theorem reborrow_i (D : DeclCtx) (Δ : TyVarCtx) : Endable D Δ Γr Ωr := by
  intro p hp
  simp only [Ωr, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · refine .mutBorrow (α := some lb) rfl (fun hd => absurd hd (live_not_dead (by simp [Γr]))) ?_
    refine .cons rfl ?_
    intro k hk
    match k, hk with
    | 0, _ => exact .box rfl (.mutLoan (α := some la) rfl u32_endable)
    | 1, _ =>
        exact .mutBorrow (α := some la) rfl (fun hd => absurd hd (live_not_dead (by simp [Γr])))
          (.mutLoan (α := some lb) rfl u32_endable)
    | 2, _ =>
        exact .mutBorrow (α := some la) rfl (fun hd => absurd hd (live_not_dead (by simp [Γr])))
          u32_endable
  · exact .mutBorrow (α := some lb) rfl (fun hd => absurd hd (live_not_dead (by simp [Γr])))
      u32_endable

/-- **(ii) rejects `reborrow`**: as if `'a` ended, `s1`'s kill-step `mut_loan 'b [u32] ≤ [u32]`
    fails, `'b` being live (frozen). -/
theorem reborrow_ii_rejects {D : DeclCtx} (hD : D.WellFormed) (Δ : TyVarCtx) :
    ¬ Endable D Δ (Γr.killSet {la}) Ωr := by
  intro h
  have hs := h ("s", .mutBorrow (some lb) tS sCr) (by simp [Ωr])
  cases hs with
  | @mutBorrow _ α _ _ he _ hc =>
      simp only [Value.mutBorrow.injEq] at he
      obtain ⟨-, -, rfl⟩ := he
      cases hc with
      | cons he hf =>
          simp only [sCr, Value.cons.injEq] at he
          obtain ⟨-, -, -, rfl⟩ := he
          have h1 := hf 1 (by simp)
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
          cases h1 with
          | @mutBorrow _ β _ _ he hks _ =>
              simp only [s1, Value.mutBorrow.injEq] at he
              obtain ⟨hβ, rfl, rfl⟩ := he
              revert hβ hks
              cases β with
              | none => exact fun hβ _ => by simp at hβ
              | some b =>
                  intro hβ hks
                  simp at hβ
                  subst hβ
                  exact loan_not_le_lit hD lb_live_kill (hks la_dead_kill)
          | lit he | var he | tuple he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he
          | resLoan he | box he | bot he | fnPtr he | adtPending he | adt he | cons he
          | symbolic he | ifThenElse he => exact absurd he (by simp [s1])
      | lit he | var he | tuple he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he
      | resLoan he | box he | bot he | fnPtr he | adtPending he | adt he | mutBorrow he
      | symbolic he | ifThenElse he => exact absurd he (by simp [sCr])
  | lit he | var he | tuple he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he
  | resLoan he | box he | bot he | fnPtr he | adtPending he | adt he | cons he | symbolic he
  | ifThenElse he => exact absurd he (by simp)

/-- (iii) accepts `reborrow`'s fold (output `s : ⊥`). -/
theorem reborrow_iii (D : DeclCtx) (Δ : TyVarCtx) : Endable D Δ Γr'' Ωr' := by
  intro p hp
  simp only [Ωr', List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact .bot rfl
  · exact .mutBorrow (α := some lb) rfl (fun hd => absurd hd (live_not_dead (by simp [Γr''])))
      u32_endable

/-! ## A fold-time kill-step does not survive to the call

After a fold that passed (i)–(iii), an in-place Reorg-Subtype of the content of a BC-dead borrow
(here a ghost loan, Subtype-MutableLoan-Same) yields *exactly* the bug's type for `x`. -/

def Γg : LftCtx where
  live := {lk}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

def Ωg : Env := ⟨[("x", .mutBorrow none u32 u32)]⟩
def Ωg' : Env := ⟨[("x", xDead)]⟩

theorem ghost_endable_before (D : DeclCtx) (Δ : TyVarCtx) : Endable D Δ Γg Ωg := by
  intro p hp
  simp only [Ωg, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact .mutBorrow (α := none) rfl (fun _ => .refl rfl) u32_endable

theorem ghost_step (D : DeclCtx) (Δ : TyVarCtx) : DirectReorg D Δ Γg Ωg Γg Ωg' := by
  refine .subtype rfl (.cons ⟨rfl, ?_⟩ .nil) ?_
  · exact .mutBorrow (α := none) (β := none) rfl rfl (.deadLe .empty) (.refl rfl)
      (.mutLoanSame (α := some lk) rfl rfl (.refl rfl))
  · intro p hp
    simp only [Ωg', List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact .mutBorrow (α := none) rfl trivial (.lit rfl)
      (.mutLoan (α := some lk) rfl (by simp [LftLiveOpt, LftLive, Γg]) (.lit rfl))

theorem ghost_not_endable_after {D : DeclCtx} (hD : D.WellFormed) (Δ : TyVarCtx) :
    ¬ Endable D Δ Γg Ωg' :=
  env_not_endable hD (by simp [Γg]) (by simp [Ωg'])

/-! ## `poll`-loop refold (`self-referential.md` §V.1, `reports/p19-bc-options.md` §1.4)

`enum Fut { ∃γ: Running(mut_loan γ Buf, &γ mut Buf), Idle(Buf) }` (`u32` for `Buf`). Before
`continue`, `poll` refolds `*f` (Α = {γ}); a local reborrow `r` of the field ended earlier (its
kill-step was checked by Reorg-EndLifetimes) and is still bound as `&∅ mut (Buf | Buf)`. -/

def lf : Lifetime := ⟨"f"⟩
def lg : Lifetime := ⟨"g"⟩

def Γp : LftCtx where
  live := {lf, lg}
  frozen := {lf}
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

def Ωp : Env := ⟨[("f", .mutBorrow (some lf) (.adt "Fut" [] [])
    (.cons "Fut" 0 [] [.mutLoan (some lg) u32, .mutBorrow (some lg) u32 u32])),
  ("r", .mutBorrow none u32 u32)]⟩

theorem poll_i (D : DeclCtx) (Δ : TyVarCtx) : Endable D Δ Γp Ωp := by
  intro p hp
  simp only [Ωp, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · refine .mutBorrow (α := some lf) rfl (fun hd => absurd hd (live_not_dead (by simp [Γp]))) ?_
    refine .cons rfl ?_
    intro k hk
    match k, hk with
    | 0, _ => exact .mutLoan (α := some lg) rfl u32_endable
    | 1, _ =>
        exact .mutBorrow (α := some lg) rfl (fun hd => absurd hd (live_not_dead (by simp [Γp])))
          u32_endable
  · exact .mutBorrow (α := none) rfl (fun _ => .refl rfl) u32_endable

/-! ## (iv) "bindings outside the folded values" is unsound at binding granularity

Variant of the bug: `t = (move s, move x)`, then fold `t.0` hiding `'h`. The binding `t`
receives `'h` in the environment split (ExtSubtype-Tuple gives it to component 0; `x`, component
1, is compared by ExtSubtype-Refl). (iv) skips `t`, hence `x`. -/

def Ωt : Env := ⟨[("t", .tuple [sC, xDead]), ("y", .mutBorrow (some lk) u32 u32),
  ("b", .bot (.box (.mutLoan (some lh) u32)))]⟩

/-- (i) rejects the tuple variant. -/
theorem tuple_i_rejects {D : DeclCtx} (hD : D.WellFormed) (Δ : TyVarCtx) :
    ¬ Endable D Δ Γfold Ωt := by
  intro h
  have ht := h ("t", .tuple [sC, xDead]) (by simp [Ωt])
  cases ht with
  | tuple he hall =>
      simp only [Value.tuple.injEq] at he
      subst he
      exact xDead_not_endable hD (by simp [Γfold]) (hall 1 (by simp))
  | lit he | var he | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | resBorrow he
  | resLoan he | box he | bot he | fnPtr he | adtPending he | adt he | cons he | symbolic he
  | ifThenElse he => exact absurd he (by simp)

/-- (iv) accepts it: every binding other than `t` is endable. -/
theorem tuple_iv_accepts (D : DeclCtx) (Δ : TyVarCtx) :
    ∀ p ∈ Ωt.bindings, p.1 ≠ "t" → p.2.Endable D Δ Γfold := by
  intro p hp hne
  simp only [Ωt, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact .mutBorrow (α := some lk) rfl (fun hd => absurd hd (live_not_dead (by simp [Γfold])))
      u32_endable
  · exact .bot rfl

end BorrowCheck.BC.Tests.FoldEndable

#print axioms BorrowCheck.BC.Tests.FoldEndable.loan_not_le_lit
#print axioms BorrowCheck.BC.Tests.FoldEndable.bug_rejected
#print axioms BorrowCheck.BC.Tests.FoldEndable.reborrow_i
#print axioms BorrowCheck.BC.Tests.FoldEndable.reborrow_ii_rejects
#print axioms BorrowCheck.BC.Tests.FoldEndable.reborrow_iii
#print axioms BorrowCheck.BC.Tests.FoldEndable.ghost_endable_before
#print axioms BorrowCheck.BC.Tests.FoldEndable.ghost_step
#print axioms BorrowCheck.BC.Tests.FoldEndable.ghost_not_endable_after
#print axioms BorrowCheck.BC.Tests.FoldEndable.poll_i
#print axioms BorrowCheck.BC.Tests.FoldEndable.tuple_i_rejects
#print axioms BorrowCheck.BC.Tests.FoldEndable.tuple_iv_accepts

end
