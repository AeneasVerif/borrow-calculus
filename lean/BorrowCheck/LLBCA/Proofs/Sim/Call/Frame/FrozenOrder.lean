module

public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.BC.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.EndContext

@[expose] public section

/-!
# Evaluation preserves the order among frozen lifetimes

Every LLBCα step keeps the frozen lifetimes frozen and keeps every ordering
between two of them: `Reorg-Equiv` is an inclusion both ways, fresh lifetimes
and added constraints only add, collapses and substitutions fix the frozen
lifetimes, `Reorg-EndLifetimes` cannot kill a frozen lifetime
(`EndableLifetimeCtx`) and `killSet` keeps every ordering, loop entry only
adds, and a nested call returns to its own caller context.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Statement Block)

/-- `Γ'` keeps every frozen lifetime of `Γ` frozen, and every ordering between
    two frozen lifetimes of `Γ`. -/
def FrozenOrderKept (Γ Γ' : LftCtx) : Prop :=
  (∀ a, a ∈ Γ.frozen → a ∈ Γ'.frozen) ∧
    ∀ a b, a ∈ Γ.frozen → b ∈ Γ.frozen →
      BC.LftLe Γ (some a) (some b) → BC.LftLe Γ' (some a) (some b)

theorem FrozenOrderKept.refl (Γ : LftCtx) : FrozenOrderKept Γ Γ :=
  ⟨fun _ ha => ha, fun _ _ _ _ hle => hle⟩

theorem FrozenOrderKept.trans {Γ₁ Γ₂ Γ₃ : LftCtx}
    (h₁ : FrozenOrderKept Γ₁ Γ₂) (h₂ : FrozenOrderKept Γ₂ Γ₃) :
    FrozenOrderKept Γ₁ Γ₃ :=
  ⟨fun a ha => h₂.1 a (h₁.1 a ha),
    fun a b ha hb hle => h₂.2 a b (h₁.1 a ha) (h₁.1 b hb) (h₁.2 a b ha hb hle)⟩

theorem FrozenOrderKept.of_le {Γ Γ' : LftCtx} (h : Γ.Le Γ') : FrozenOrderKept Γ Γ' :=
  ⟨h.2.1, fun _ _ _ _ hle => h.2.2 _ _ hle⟩

/-- An ordering from a live source only uses stored constraints, so it is
    transported along any map of lifetimes sending each stored constraint to a
    derivable one. -/
theorem lftLe_map_of_liveNonempty {Γ Γ' : LftCtx} (f : Lifetime → Lifetime)
    (hc : ∀ c ∈ Γ.constraints,
      BC.LftLe Γ' (some (f c.shorter)) (some (f c.longer)))
    {x y : Option Lifetime} (h : BC.LftLe Γ x y) :
    BC.LftLiveNonempty Γ x → BC.LftLe Γ' (x.map f) (y.map f) := by
  induction h with
  | refl heq =>
      intro _
      exact .refl (congrArg (Option.map f) heq)
  | assum hmem =>
      intro _
      exact hc _ hmem
  | @trans a b c h₁ h₂ ih₁ ih₂ =>
      intro hlive
      have hlive' : BC.LftLiveNonempty Γ b := by
        by_contra hn
        exact (BC.LftDead.iff_not_liveNonempty.mp
          (BC.LftDead.leDead (BC.LftDead.iff_not_liveNonempty.mpr hn) h₁)) hlive
      exact .trans (ih₁ hlive) (ih₂ hlive')
  | deadLe hd =>
      intro hlive
      exact (BC.LftDead.iff_not_liveNonempty.mp hd hlive).elim

/-- The identity instance of `lftLe_map_of_liveNonempty`. -/
theorem lftLe_of_constraints {Γ Γ' : LftCtx}
    (hc : ∀ c ∈ Γ.constraints, BC.LftLe Γ' (some c.shorter) (some c.longer))
    {a b : Lifetime} (ha : BC.LftLive Γ a) (h : BC.LftLe Γ (some a) (some b)) :
    BC.LftLe Γ' (some a) (some b) :=
  lftLe_map_of_liveNonempty id hc h ha

/-- Substituting lifetimes by a map fixing the frozen lifetimes keeps them and
    their orderings. -/
theorem FrozenOrderKept.substLifetimes {Γ : LftCtx} {σ : Lifetime → Lifetime}
    (hfixed : ∀ a ∈ Γ.frozen, σ a = a) :
    FrozenOrderKept Γ (BC.LftCtx.substLifetimes σ Γ) := by
  refine ⟨fun a ha => Finset.mem_image.mpr ⟨a, ha, hfixed a ha⟩, ?_⟩
  intro a b ha hb hle
  have h := lftLe_map_of_liveNonempty (Γ' := BC.LftCtx.substLifetimes σ Γ) σ
    (fun c hc => .assum (Finset.mem_image.mpr ⟨c, hc, rfl⟩)) hle
    (Γ.frozenLive ha)
  simp only [Option.map_some, hfixed a ha, hfixed b hb] at h
  exact h

theorem FrozenOrderKept.directReorg {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω Ω' : Env} (h : DirectReorg D Δ Γ Ω Γ' Ω') :
    FrozenOrderKept Γ Γ' := by
  cases h with
  | equiv hle _ _ => exact .of_le hle
  | freshLifetime _ hΓ _ =>
      subst hΓ
      exact ⟨fun _ ha => ha, fun _ _ ha _ hle =>
        lftLe_of_constraints (Γ := Γ) (Γ' := Γ.addLive _) (fun _ hc => .assum hc)
          (Γ.frozenLive ha) hle⟩
  | addConstraint _ _ hΓ _ =>
      subst hΓ
      exact ⟨fun _ ha => ha, fun _ _ ha _ hle =>
        lftLe_of_constraints (Γ := Γ) (fun _ hc => .assum (Finset.mem_insert_of_mem hc))
          (Γ.frozenLive ha) hle⟩
  | collapseLifetimes _ _ hα hfixed hΓ _ =>
      subst hΓ
      refine FrozenOrderKept.substLifetimes (fun a ha => hfixed a ?_)
      rintro rfl
      exact hα ha
  | substLifetimes _ hfixed hΓ _ =>
      subst hΓ
      exact FrozenOrderKept.substLifetimes hfixed
  | subtype hΓ _ _ =>
      subst hΓ
      exact .refl _
  | endLifetimes hend _ hΓ _ _ _ _ =>
      subst hΓ
      refine ⟨fun a ha => ?_, fun _ _ _ _ hle => hle.killSet_mono _⟩
      rw [hend.killSet_frozen]
      exact ha
  | freshSymbolic _ _ _ _ hΓ =>
      subst hΓ
      exact .refl _
  | addIfThenElseTrue _ _ _ _ _ _ hΓ =>
      subst hΓ
      exact .refl _
  | addIfThenElseFalse _ _ _ _ _ _ hΓ =>
      subst hΓ
      exact .refl _

theorem FrozenOrderKept.reorg {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω Ω' : Env} (h : Reorg D Δ Γ Ω Γ' Ω') :
    FrozenOrderKept Γ Γ' := by
  have key : ∀ {s t : LftCtx × Env},
      Relation.ReflTransGen
        (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) s t →
      FrozenOrderKept s.1 t.1 := by
    intro s t hst
    induction hst with
    | refl => exact .refl _
    | tail _ hstep ih => exact ih.trans (.directReorg hstep)
  exact key h

/-- The outcome of an evaluation from `Γ` keeps the frozen order of `Γ`. -/
def Outcome.FrozenOrderKept (Γ : LftCtx) (o : Outcome) : Prop :=
  ∀ r Γ' Ω', o = .state r Γ' Ω' → LLBCA.FrozenOrderKept Γ Γ'

private theorem Outcome.FrozenOrderKept.lift {Γ : LftCtx} {o o' : Outcome}
    (h : o.FrozenOrderKept Γ) (hlift : o.lift = some o') : o'.FrozenOrderKept Γ := by
  intro r Γ' Ω' ho'
  subst ho'
  cases o with
  | abort => simp only [Outcome.lift, Option.some.injEq, reduceCtorEq] at hlift
  | outOfFuel => simp only [Outcome.lift, Option.some.injEq, reduceCtorEq] at hlift
  | state r₀ Γ₀ Ω₀ =>
      cases r₀ with
      | unit => simp only [Outcome.lift, reduceCtorEq] at hlift
      | «return» =>
          simp only [Outcome.lift, Option.some.injEq, Outcome.state.injEq] at hlift
          exact hlift.2.1 ▸ h _ _ _ rfl
      | «break» m =>
          cases m with
          | zero =>
              simp only [Outcome.lift, Option.some.injEq, Outcome.state.injEq] at hlift
              exact hlift.2.1 ▸ h _ _ _ rfl
          | succ m =>
              simp only [Outcome.lift, Option.some.injEq, Outcome.state.injEq] at hlift
              exact hlift.2.1 ▸ h _ _ _ rfl
      | «continue» m =>
          cases m with
          | zero => simp only [Outcome.lift, reduceCtorEq] at hlift
          | succ m =>
              simp only [Outcome.lift, Option.some.injEq, Outcome.state.injEq] at hlift
              exact hlift.2.1 ▸ h _ _ _ rfl

private theorem Outcome.FrozenOrderKept.same {Γ : LftCtx} {r : BC.Result} {Ω : Env} :
    (Outcome.state r Γ Ω).FrozenOrderKept Γ := by
  intro r' Γ' Ω' ho
  cases ho
  exact .refl _

/-- Statement evaluation keeps the frozen order of its entry context. -/
theorem EvalStmt.frozenOrderKept {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {n : Nat} {s : Statement} {o : Outcome}
    (h : EvalStmt D Δ Γ Ω n s o) : o.FrozenOrderKept Γ := by
  apply EvalStmt.rec (t := h)
    (motive_1 := fun Γ _ _ _ o _ => o.FrozenOrderKept Γ)
    (motive_2 := fun Γ _ _ _ o _ => o.FrozenOrderKept Γ)
  case abort =>
      intros
      rename_i ho
      subst ho
      intro _ _ _ hs
      cases hs
  case nop =>
      intros
      rename_i ho
      subst ho
      exact .same
  case «return» =>
      intros
      rename_i ho
      subst ho
      exact .same
  case «break» =>
      intros
      rename_i ho
      subst ho
      exact .same
  case «continue» =>
      intros
      rename_i ho
      subst ho
      exact .same
  case assign =>
      intros
      rename_i ho
      subst ho
      exact .same
  case free =>
      intros
      rename_i ho
      subst ho
      exact .same
  case switchBranch =>
      intros
      rename_i ih
      exact ih
  case switchFallback =>
      intros
      rename_i ih
      exact ih
  case switchSymbolic =>
      intros
      rename_i ih
      exact ih
  case «match» =>
      intros
      rename_i ih
      exact ih
  case loopOutOfFuel =>
      intros
      rename_i ho
      subst ho
      intro _ _ _ hs
      cases hs
  case loopContinue =>
      intros
      rename_i hleΓ _ _ _ _ ihblock ihstmt
      intro r Γ'' Ω'' ho
      exact (FrozenOrderKept.of_le hleΓ).trans
        ((ihblock _ _ _ rfl).trans (ihstmt r Γ'' Ω'' ho))
  case loopExit =>
      intros
      rename_i hleΓ _ _ _ hlift ih
      intro r Γ'' Ω'' ho
      have ih' : Outcome.FrozenOrderKept _ _ := ih
      exact (FrozenOrderKept.of_le hleΓ).trans (ih'.lift hlift r Γ'' Ω'' ho)
  case callOutOfFuel =>
      intros
      rename_i ho
      subst ho
      intro _ _ _ hs
      cases hs
  case callBodyReturn =>
      intros
      rename_i ho _
      subst ho
      exact .same
  case callBodyStop =>
      intros
      rename_i hstop _
      intro r Γ' Ω' ho
      subst ho
      rcases hstop with habort | hfuel
      · cases habort
      · cases hfuel
  case empty =>
      intros
      rename_i hreorg ho
      subst ho
      intro r Γ' Ω' ho
      cases ho
      exact .reorg hreorg
  case seqContinue =>
      intros
      rename_i hreorg _ _ ihstmt ihblock
      intro r Γ' Ω' ho
      exact (FrozenOrderKept.reorg hreorg).trans
        ((ihstmt _ _ _ rfl).trans (ihblock r Γ' Ω' ho))
  case seqExit =>
      intros
      rename_i hreorg _ _ ih
      intro r Γ' Ω' ho
      exact (FrozenOrderKept.reorg hreorg).trans (ih r Γ' Ω' ho)

/-- Block evaluation keeps the frozen order of its entry context. The
    statement motive is trivial: statements are handled by
    `EvalStmt.frozenOrderKept`. -/
theorem EvalBlock.frozenOrderKept {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {n : Nat} {b : Block} {o : Outcome}
    (h : EvalBlock D Δ Γ Ω n b o) : o.FrozenOrderKept Γ := by
  apply EvalBlock.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ _ _ _ o _ => o.FrozenOrderKept Γ)
  case abort => intros; trivial
  case nop => intros; trivial
  case «return» => intros; trivial
  case «break» => intros; trivial
  case «continue» => intros; trivial
  case assign => intros; trivial
  case free => intros; trivial
  case switchBranch => intros; trivial
  case switchFallback => intros; trivial
  case switchSymbolic => intros; trivial
  case «match» => intros; trivial
  case loopOutOfFuel => intros; trivial
  case loopContinue => intros; trivial
  case loopExit => intros; trivial
  case callOutOfFuel => intros; trivial
  case callBodyReturn => intros; trivial
  case callBodyStop => intros; trivial
  case empty =>
      intros
      rename_i hreorg ho
      subst ho
      intro r Γ' Ω' ho
      cases ho
      exact .reorg hreorg
  case seqContinue =>
      intros
      rename_i hreorg hstmt _ _ ihblock
      intro r Γ' Ω' ho
      exact (FrozenOrderKept.reorg hreorg).trans
        ((hstmt.frozenOrderKept _ _ _ rfl).trans (ihblock r Γ' Ω' ho))
  case seqExit =>
      intros
      rename_i hreorg hstmt _ _
      intro r Γ' Ω' ho
      exact (FrozenOrderKept.reorg hreorg).trans (hstmt.frozenOrderKept r Γ' Ω' ho)

end BorrowCheck.LLBCA

end
