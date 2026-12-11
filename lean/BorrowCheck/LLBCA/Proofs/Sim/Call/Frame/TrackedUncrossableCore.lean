module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PinCarry
public import BorrowCheck.LLBCA.Proofs.BotShape

@[expose] public section

/-! # P3, the definitions and the value-level transports (proof layer)

Design v17 R22–R23 (route (A), P3); `reports/bc3-w1-r17.md` part 2, `reports/bc3-w1-r18.md`.
Split from `TrackedUncrossable.lean` so that the fold pass (`Reorg/FoldPass.lean`) can state its
P3 component.

* `Value.WrapCrossableAt` and `Env.TrackedUncrossable` (P3, relative to the carry's tracked
  family `L`); `Env.TrackedUncrossable.crossed`.
* Pull-backs across a `⊥` insertion (`Value.WrapCrossableAt.write_back`, the wrap) and across a
  same-children node rewrite (`Value.WrapCrossableAt.write_back_same`, the pin, the view change
  and the fold pass's leaf steps). Their environment forms are
  `Env.TrackedUncrossable.envWrite_bot` and `Env.TrackedUncrossable.envWrite_same`.
* `Env.TrackedUncrossable.mono`, `Env.TrackedUncrossable.of_outFrames_eq`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-! ### Box/borrow paths and structural paths passing conditionals (round 20, F2) -/

/-- Proof-only (round 20, `reports/bc3-w1-r20.md` F2): a box/tuple/borrow path that also passes
    the content of a conditional value (`ite`). P3 reads crossability along these, so that
    removing a conditional (`Env.expandFn`) cannot make a borrow crossable. -/
def Value.BoxBorrowIteAlong : Value → PathElems → Prop
  | _, [] => True
  | .box v, .deref :: P => v.BoxBorrowIteAlong P
  | .mutBorrow _ _ _ _ _ v, .deref :: P => v.BoxBorrowIteAlong P
  | .tuple vs, .field i :: P => ∃ v, vs[i]? = some v ∧ v.BoxBorrowIteAlong P
  | .ifThenElse _ _ v _ _, .ifThenElse :: P => v.BoxBorrowIteAlong P
  | .fakeMutLoan _ v, .loan :: P => v.BoxBorrowIteAlong P
  | .shrLoan _ _ _ v, .loan :: P => v.BoxBorrowIteAlong P
  | .resLoan true _ _ _ _ v _ _ _ _ _, .loan :: P => v.BoxBorrowIteAlong P
  | .activatedResLoan _ _ _ _ _ v, .loan :: P => v.BoxBorrowIteAlong P
  | .activatedResBorrow _ _ _ _ v, .loan :: P => v.BoxBorrowIteAlong P
  | _, _ :: _ => False

/-- The BC path of a box/borrow path passing conditionals: conditionals are transparent. -/
def PathElems.toBCI : PathElems → BC.PathElems
  | [] => []
  | .ifThenElse :: P => PathElems.toBCI P
  | .loan :: P => PathElems.toBCI P
  | .field i :: P => .field i :: PathElems.toBCI P
  | _ :: P => .deref :: PathElems.toBCI P


theorem PathElems.toBCI_append : ∀ (A B : PathElems),
    PathElems.toBCI (A ++ B) = PathElems.toBCI A ++ PathElems.toBCI B
  | [], _ => rfl
  | e :: A, B => by
      cases e with
      | ifThenElse => simp only [List.cons_append, PathElems.toBCI, PathElems.toBCI_append A B]
      | field i => simp only [List.cons_append, PathElems.toBCI, PathElems.toBCI_append A B]
      | deref | loan | bot | var | cycle =>
          simp only [List.cons_append, PathElems.toBCI, PathElems.toBCI_append A B]

/-- A box/borrow path passes conditionals vacuously. -/
theorem Value.BoxBorrowAlong.toIte :
    ∀ {P : PathElems} {v : Value}, v.BoxBorrowAlong P → v.BoxBorrowIteAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
    cases v with
    | box w =>
        cases e with
        | deref => exact Value.BoxBorrowAlong.toIte (P := P) (v := w) h
        | _ => simp [Value.BoxBorrowAlong] at h
    | mutBorrow _ _ _ _ _ w =>
        cases e with
        | deref => exact Value.BoxBorrowAlong.toIte (P := P) (v := w) h
        | _ => simp [Value.BoxBorrowAlong] at h
    | tuple vs =>
        cases e with
        | field i =>
            obtain ⟨u, hu, hP⟩ := h
            exact ⟨u, hu, Value.BoxBorrowAlong.toIte hP⟩
        | _ => simp [Value.BoxBorrowAlong] at h
    | bot o τ => cases o with | none | some _ => simp [Value.BoxBorrowAlong] at h
    | _ => simp [Value.BoxBorrowAlong] at h

/-- On a box/borrow path (no conditional), the two BC paths agree. -/
theorem Value.BoxBorrowAlong.toBCI_eq :
    ∀ {P : PathElems} {v : Value}, v.BoxBorrowAlong P → PathElems.toBCI P = PathElems.toBCBB P
  | [], _, _ => rfl
  | e :: P, v, h => by
    cases v with
    | box w =>
        cases e with
        | deref =>
            simp only [PathElems.toBCI, PathElems.toBCBB]
            rw [Value.BoxBorrowAlong.toBCI_eq (v := w) h]
        | _ => simp [Value.BoxBorrowAlong] at h
    | mutBorrow _ _ _ _ _ w =>
        cases e with
        | deref =>
            simp only [PathElems.toBCI, PathElems.toBCBB]
            rw [Value.BoxBorrowAlong.toBCI_eq (v := w) h]
        | _ => simp [Value.BoxBorrowAlong] at h
    | tuple vs =>
        cases e with
        | field i =>
            obtain ⟨u, -, hP⟩ := h
            simp only [PathElems.toBCI, PathElems.toBCBB]
            rw [Value.BoxBorrowAlong.toBCI_eq hP]
        | _ => simp [Value.BoxBorrowAlong] at h
    | bot o τ => cases o with | none | some _ => simp [Value.BoxBorrowAlong] at h
    | _ => simp [Value.BoxBorrowAlong] at h

/-- A box/borrow/conditional step through `e` is a single step at `e` followed by such a path of
    the child. -/
theorem Value.boxBorrowIteAlong_cons_iff {v : Value} {e : PathElem} {Y : PathElems} :
    v.BoxBorrowIteAlong (e :: Y) ↔
      v.BoxBorrowIteAlong [e] ∧ ∃ c, v.childAt e = some c ∧ c.BoxBorrowIteAlong Y := by
  cases v with
  | bot o τ =>
      cases o with | none | some _ => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong, Value.childAt]
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.BoxBorrowIteAlong, Value.childAt]
          exact ⟨fun ⟨c, hc, hY⟩ => ⟨⟨c, hc, trivial⟩, c, hc, hY⟩, fun ⟨_, c, hc, hY⟩ => ⟨c, hc, hY⟩⟩
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.BoxBorrowIteAlong, Value.childAt]
  | resLoan res =>
      cases res with | false | true => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong, Value.childAt]
  | shrLoan vis =>
      cases vis with
      | false | true =>
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.BoxBorrowIteAlong, Value.childAt]
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr | ifThenElse => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong, Value.childAt]

/-- A single box/borrow/conditional step is a box/borrow step, enters a conditional, or (round 26,
    M3a) enters a loan node that folded spines pass. -/
theorem Value.boxBorrowIteAlong_single {v : Value} {e : PathElem} :
    v.BoxBorrowIteAlong [e] ↔ v.BoxBorrowAlong [e] ∨ (e = .ifThenElse ∧ ∃ c, v.childAt e = some c) ∨
      (e = .loan ∧ v.FoldedSpineAlong [.loan]) := by
  cases v with
  | bot o τ =>
      cases o with | none | some _ => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong, Value.BoxBorrowAlong, Value.childAt, Value.FoldedSpineAlong]
  | resLoan res =>
      cases res with
      | false | true => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong, Value.BoxBorrowAlong, Value.childAt, Value.FoldedSpineAlong]
  | shrLoan vis =>
      cases vis with
      | false | true =>
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.BoxBorrowIteAlong, Value.BoxBorrowAlong, Value.childAt, Value.FoldedSpineAlong]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr | ifThenElse => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong, Value.BoxBorrowAlong, Value.childAt, Value.FoldedSpineAlong]

/-- **Box/borrow/conditional paths of a same-children rewrite** follow from its box/borrow paths:
    the rewrite keeps the children, and only a conditional has a conditional child. -/
theorem Value.boxBorrowIteAlong_of_same {x u : Value} (hc : ∀ e, x.childAt e = u.childAt e)
    (hB : ∀ Y, x.BoxBorrowAlong Y → u.BoxBorrowAlong Y)
    (hS : ∀ Y, x.FoldedSpineAlong Y → u.FoldedSpineAlong Y) :
    ∀ Y, x.BoxBorrowIteAlong Y → u.BoxBorrowIteAlong Y
  | [], _ => trivial
  | e :: Y, h => by
      obtain ⟨hs, c, hcx, hY⟩ := Value.boxBorrowIteAlong_cons_iff.mp h
      refine Value.boxBorrowIteAlong_cons_iff.mpr ⟨?_, c, (hc e) ▸ hcx, hY⟩
      rcases Value.boxBorrowIteAlong_single.mp hs with hs' | ⟨rfl, c', hc'⟩ | ⟨rfl, hl⟩
      · exact Value.boxBorrowIteAlong_single.mpr (.inl (hB _ hs'))
      · exact Value.boxBorrowIteAlong_single.mpr (.inr (.inl ⟨rfl, c', (hc _) ▸ hc'⟩))
      · exact Value.boxBorrowIteAlong_single.mpr (.inr (.inr ⟨rfl, hS _ hl⟩))

/-- Proof-only (design v17 R22.1, BC-aligned paths): **the borrow at `S` of `root` is
    wrap-crossable**. Some folded value `K` is read at a folded spine `Q` of `root` with
    `S = Q ++ field k :: R`, and a box/borrow path of `K`'s field `k` goes through the borrow's
    deref (`R ++ deref :: P₂`) to a `⊥` of the field typing, structurally. This is exactly where a
    depth ⊥-wrap of `K`'s field (`Env.PostWrapStep`) could be placed so that it crosses the
    borrow. Round 20 (F2, `reports/bc3-w1-r20.md`): the box/borrow path may also pass the content
    of a conditional value (`Value.BoxBorrowIteAlong`), and the structural path of the field
    typing may enter either branch of a conditional type (`BC.Ty.StructAtI`, conditionals
    transparent in `PathElems.toBCI`). Round 26 (M3a, `reports/bc3-w1-r26.md`): the box/borrow
    path also passes, through `.loan`, the loan nodes folded spines pass (shared loans of either
    visibility, fake mutable loans, `RL(true)`, ARL, ARB), and BC paths skip that step; so the
    dead-hidden cleanup and the hidden wrap keep crossability. This asks more of P3 than the walk needs (every crossing
    of the walk is such a path, `Env.TrackedUncrossable.crossed`), and makes P3 stable under the
    removal of conditionals (`Env.expandFn`). -/
def Value.WrapCrossableAt (D : BC.DeclCtx) (root : Value) (S : PathElems) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (k : Nat) (_ : k < vs.length) (R P₂ : PathElems),
    S = Q ++ .field k :: R ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    vs[k].BoxBorrowIteAlong (R ++ .deref :: P₂) ∧
    ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length), ∃ A : BC.Ty,
        BC.Ty.StructAtI (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
          (PathElems.toBCI (R ++ .deref :: P₂)) (.bot A)

/-- Proof-only: **P3** (design v17 R23.2, `Env.TrackedUncrossable`), relative to the carry's
    tracked family `L` (round 18, `reports/bc3-w1-r18.md` part 2; R23.2 bounds it by `Γ.live`
    instead, and `L k ⊆ Γ.frozen ⊆ Γ.live` at every use, so this form asks less). At every
    depth `k`, a mutable borrow of a named binding of the frames below the current one of
    `outFrames^[k] Ω` is not wrap-crossable when its initial lifetime or its view is tracked
    there: in `L k` and outside `Φ k`. -/
def Env.TrackedUncrossable (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) →
    ¬ root.WrapCrossableAt D π.projs

/-- **Under P3, a borrow crossed by a depth wrap at an outer named binding is untracked** at every
    depth `d` whose frames below the current one contain the binding. -/
theorem Env.TrackedUncrossable.crossed {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (hP3 : Env.TrackedUncrossable D L Φ Ω) {i : Nat} {x : String} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {A : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].BoxBorrowAlong P)
    (hbot : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCBB P)
          (.bot A))
    {d : Nat} (hoff : Call.Env.outOffset (d + 1) Ω ≤ i)
    {P₁ P₂ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hPe : P = P₁ ++ .deref :: P₂)
    (h₁ : Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ¬ ((α₀ ∈ L d ∧ α₀ ∉ Φ d) ∨ ∃ a, α = some a ∧ a ∈ L d ∧ a ∉ Φ d) := by
  intro htr
  have hoff' : Call.Env.outOffset d Ω +
      (Env.outFrames^[d] Ω).curFrame.bindings.length ≤ i := by
    rw [← Call.Env.outOffset_succ_iterate]
    exact hoff
  have hge : Call.Env.outOffset d Ω ≤ i := le_trans (Nat.le_add_right _ _) hoff'
  have hb : (Env.outFrames^[d] Ω).bindings[i - Call.Env.outOffset d Ω]? =
      some (.named x, root) := by
    rw [Call.Env.iterate_outFrames_getElem?, Nat.sub_add_cancel hge]
    exact hget
  have hrd : Read root (Q ++ .field k :: P₁) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt], h₁⟩)
  subst hPe
  refine hP3 d ⟨i - Call.Env.outOffset d Ω, Q ++ .field k :: P₁⟩ x root ℓ α₀ α τ_p_0 τ_p w
    ?_ hb hrd htr ⟨Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P₁, P₂, rfl, hQ, hrK,
      hP.toIte, fun T_d hT hk' => ⟨A, by
        rw [hP.toBCI_eq]
        exact (hbot T_d hT hk').toI⟩⟩
  unfold Env.OutsideCurFrame
  show (Env.outFrames^[d] Ω).curFrame.bindings.length ≤ i - Call.Env.outOffset d Ω
  omega

/-! ### P3 is kept by a walk step: pull-backs across a `⊥` write -/

/-- **Box/borrow paths pull back across a write of a non-traversable node**, and never pass
    strictly below the written position. -/
theorem Value.BoxBorrowAlong.write_back {v x v' : Value} {W : PathElems}
    (hw : Write v W x v') (hx : ∀ e Y, ¬ x.BoxBorrowAlong (e :: Y)) :
    ∀ {Y : PathElems}, v'.BoxBorrowAlong Y → v.BoxBorrowAlong Y ∧ ∀ e T, Y ≠ W ++ e :: T := by
  induction hw with
  | base hp ho =>
      subst hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y => exact absurd hY (hx e Y)
  | derefBox hv hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | deref =>
              obtain ⟨h₁, h₂⟩ := ih hx (by simpa [Value.BoxBorrowAlong] using hY)
              exact ⟨by simpa [Value.BoxBorrowAlong] using h₁, fun e T h => h₂ e T (by simpa using h)⟩
          | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at hY
  | derefMutBorrow hv hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | deref =>
              obtain ⟨h₁, h₂⟩ := ih hx (by simpa [Value.BoxBorrowAlong] using hY)
              exact ⟨by simpa [Value.BoxBorrowAlong] using h₁, fun e T h => h₂ e T (by simpa using h)⟩
          | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at hY
  | @fieldTuple _ _ _ v_i v_i' vs i _ _ hv hi hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | field j =>
              obtain ⟨u, hu, hY'⟩ := hY
              by_cases hj : j = i
              · subst hj
                have hlt : j < vs.length := (List.getElem?_eq_some_iff.mp hi).1
                rw [List.getElem?_set_self hlt] at hu
                cases hu
                obtain ⟨h₁, h₂⟩ := ih hx hY'
                exact ⟨⟨v_i, hi, h₁⟩, fun e T h => h₂ e T (by simpa using h)⟩
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hu
                exact ⟨⟨u, hu, hY'⟩, fun e T h => by
                  simp only [List.cons_append, List.cons.injEq, PathElem.field.injEq] at h
                  exact hj h.1⟩
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.BoxBorrowAlong] at hY
  | var hv hp ho _ _ | pinnedMutBorrow hv hp ho _ _ | cyclicMutBorrow hv hp ho _ _
  | deadMutBorrow hv hp ho _ _ | deadShrBorrow hv hp ho _ _
  | virtualMutLoan hv hp ho _ _ | fakeMutLoan hv hp ho _ _ | bot hv hp ho _ _
  | shrLoan hv hp ho _ _ | activatedResBorrow hv hp ho _ _ | resLoan hv hp ho _ _
  | activatedResLoan hv hp ho _ _ | cyclicResLoan hv hp ho _ _ | ifThenElse hv hp ho _ _ =>
      subst hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y => simp [Value.BoxBorrowAlong] at hY
  | fieldAdt hv _ hp ho _ _ | fieldVariants hv _ hp ho _ _ =>
      subst hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y => simp [Value.BoxBorrowAlong] at hY
/-- **Box/borrow/conditional paths (round 20, F2) pull back across a write of a non-traversable node**, and never pass
    strictly below the written position. -/
theorem Value.BoxBorrowIteAlong.write_back {v x v' : Value} {W : PathElems}
    (hw : Write v W x v') (hx : ∀ e Y, ¬ x.BoxBorrowIteAlong (e :: Y)) :
    ∀ {Y : PathElems}, v'.BoxBorrowIteAlong Y → v.BoxBorrowIteAlong Y ∧ ∀ e T, Y ≠ W ++ e :: T := by
  induction hw with
  | base hp ho =>
      subst hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y => exact absurd hY (hx e Y)
  | derefBox hv hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | deref =>
              obtain ⟨h₁, h₂⟩ := ih hx (by simpa [Value.BoxBorrowIteAlong] using hY)
              exact ⟨by simpa [Value.BoxBorrowIteAlong] using h₁, fun e T h => h₂ e T (by simpa using h)⟩
          | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at hY
  | derefMutBorrow hv hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | deref =>
              obtain ⟨h₁, h₂⟩ := ih hx (by simpa [Value.BoxBorrowIteAlong] using hY)
              exact ⟨by simpa [Value.BoxBorrowIteAlong] using h₁, fun e T h => h₂ e T (by simpa using h)⟩
          | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at hY
  | @fieldTuple _ _ _ v_i v_i' vs i _ _ hv hi hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | field j =>
              obtain ⟨u, hu, hY'⟩ := hY
              by_cases hj : j = i
              · subst hj
                have hlt : j < vs.length := (List.getElem?_eq_some_iff.mp hi).1
                rw [List.getElem?_set_self hlt] at hu
                cases hu
                obtain ⟨h₁, h₂⟩ := ih hx hY'
                exact ⟨⟨v_i, hi, h₁⟩, fun e T h => h₂ e T (by simpa using h)⟩
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hu
                exact ⟨⟨u, hu, hY'⟩, fun e T h => by
                  simp only [List.cons_append, List.cons.injEq, PathElem.field.injEq] at h
                  exact hj h.1⟩
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.BoxBorrowIteAlong] at hY
  | var hv hp ho _ _ | pinnedMutBorrow hv hp ho _ _ | cyclicMutBorrow hv hp ho _ _
  | deadMutBorrow hv hp ho _ _ | deadShrBorrow hv hp ho _ _
  | virtualMutLoan hv hp ho _ _ | bot hv hp ho _ _ | cyclicResLoan hv hp ho _ _ =>
      subst hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y => simp [Value.BoxBorrowIteAlong] at hY
  | shrLoan hv hp ho _ ih | fakeMutLoan hv hp ho _ ih | activatedResBorrow hv hp ho _ ih
  | activatedResLoan hv hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | loan =>
              obtain ⟨h₁, h₂⟩ := ih hx (by simpa [Value.BoxBorrowIteAlong] using hY)
              exact ⟨by simpa [Value.BoxBorrowIteAlong] using h₁,
                fun e T h => h₂ e T (by simpa using h)⟩
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at hY
  | @resLoan _ _ _ _ _ res _ _ _ _ _ _ _ _ _ _ _ hv hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | loan =>
              cases res with
              | true =>
                  obtain ⟨h₁, h₂⟩ := ih hx (by simpa [Value.BoxBorrowIteAlong] using hY)
                  exact ⟨by simpa [Value.BoxBorrowIteAlong] using h₁,
                    fun e T h => h₂ e T (by simpa using h)⟩
              | false => simp [Value.BoxBorrowIteAlong] at hY
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at hY
  | fieldAdt hv _ hp ho _ _ | fieldVariants hv _ hp ho _ _ =>
      subst hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y => simp [Value.BoxBorrowIteAlong] at hY
  | ifThenElse hv hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | ifThenElse =>
              obtain ⟨h₁, h₂⟩ := ih hx (by simpa [Value.BoxBorrowIteAlong] using hY)
              exact ⟨by simpa [Value.BoxBorrowIteAlong] using h₁,
                fun e T h => h₂ e T (by simpa using h)⟩
          | deref | loan | bot | var | cycle | field _ => simp [Value.BoxBorrowIteAlong] at hY


/-- **Folded spines pull back across a write of a non-traversable node**, and never pass
    strictly below the written position. -/
theorem Value.FoldedSpineAlong.write_back {v x v' : Value} {W : PathElems}
    (hw : Write v W x v') (hx : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) :
    ∀ {Y : PathElems}, v'.FoldedSpineAlong Y → v.FoldedSpineAlong Y ∧ ∀ e T, Y ≠ W ++ e :: T := by
  induction hw with
  | base hp ho =>
      subst hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y => exact absurd hY (hx e Y)
  | derefBox hv hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | deref =>
              obtain ⟨h₁, h₂⟩ := ih hx (by simpa [Value.FoldedSpineAlong] using hY)
              exact ⟨by simpa [Value.FoldedSpineAlong] using h₁,
                fun e T h => h₂ e T (by simpa using h)⟩
          | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | derefMutBorrow hv hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | deref =>
              obtain ⟨h₁, h₂⟩ := ih hx (by simpa [Value.FoldedSpineAlong] using hY)
              exact ⟨by simpa [Value.FoldedSpineAlong] using h₁,
                fun e T h => h₂ e T (by simpa using h)⟩
          | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | fakeMutLoan hv hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | loan =>
              obtain ⟨h₁, h₂⟩ := ih hx (by simpa [Value.FoldedSpineAlong] using hY)
              exact ⟨by simpa [Value.FoldedSpineAlong] using h₁,
                fun e T h => h₂ e T (by simpa using h)⟩
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | shrLoan hv hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | loan =>
              obtain ⟨h₁, h₂⟩ := ih hx (by simpa [Value.FoldedSpineAlong] using hY)
              exact ⟨by simpa [Value.FoldedSpineAlong] using h₁,
                fun e T h => h₂ e T (by simpa using h)⟩
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | activatedResBorrow hv hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | loan =>
              obtain ⟨h₁, h₂⟩ := ih hx (by simpa [Value.FoldedSpineAlong] using hY)
              exact ⟨by simpa [Value.FoldedSpineAlong] using h₁,
                fun e T h => h₂ e T (by simpa using h)⟩
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | activatedResLoan hv hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | loan =>
              obtain ⟨h₁, h₂⟩ := ih hx (by simpa [Value.FoldedSpineAlong] using hY)
              exact ⟨by simpa [Value.FoldedSpineAlong] using h₁,
                fun e T h => h₂ e T (by simpa using h)⟩
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | ifThenElse hv hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | ifThenElse =>
              obtain ⟨h₁, h₂⟩ := ih hx (by simpa [Value.FoldedSpineAlong] using hY)
              exact ⟨by simpa [Value.FoldedSpineAlong] using h₁,
                fun e T h => h₂ e T (by simpa using h)⟩
          | deref | loan | bot | var | cycle | field _ => simp [Value.FoldedSpineAlong] at hY
  | @resLoan _ _ _ _ _ res _ _ _ _ _ _ _ _ _ _ _ hv hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | loan =>
              cases res with
              | true =>
                  obtain ⟨h₁, h₂⟩ := ih hx (by simpa [Value.FoldedSpineAlong] using hY)
                  exact ⟨by simpa [Value.FoldedSpineAlong] using h₁,
                    fun e T h => h₂ e T (by simpa using h)⟩
              | false => simp [Value.FoldedSpineAlong] at hY
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | @fieldTuple _ _ _ v_i v_i' vs i _ _ hv hi hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | field j =>
              obtain ⟨u, hu, hY'⟩ := hY
              by_cases hj : j = i
              · subst hj
                have hlt : j < vs.length := (List.getElem?_eq_some_iff.mp hi).1
                rw [List.getElem?_set_self hlt] at hu
                cases hu
                obtain ⟨h₁, h₂⟩ := ih hx hY'
                exact ⟨⟨v_i, hi, h₁⟩, fun e T h => h₂ e T (by simpa using h)⟩
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hu
                exact ⟨⟨u, hu, hY'⟩, fun e T h => by
                  simp only [List.cons_append, List.cons.injEq, PathElem.field.injEq] at h
                  exact hj h.1⟩
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | @fieldAdt _ _ _ v_i v_i' _ _ _ _ _ vs _ _ _ i _ _ hv hi hp ho _ ih
  | @fieldVariants _ _ _ v_i v_i' _ _ _ vs _ i _ _ hv hi hp ho _ ih =>
      subst hv hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y =>
          cases e with
          | field j =>
              obtain ⟨u, hu, hY'⟩ := hY
              by_cases hj : j = i
              · subst hj
                have hlt : j < vs.length := (List.getElem?_eq_some_iff.mp hi).1
                rw [List.getElem?_set_self hlt] at hu
                cases hu
                obtain ⟨h₁, h₂⟩ := ih hx hY'
                exact ⟨⟨v_i, hi, h₁⟩, fun e T h => h₂ e T (by simpa using h)⟩
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hu
                exact ⟨⟨u, hu, hY'⟩, fun e T h => by
                  simp only [List.cons_append, List.cons.injEq, PathElem.field.injEq] at h
                  exact hj h.1⟩
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | var hv hp ho _ _ | pinnedMutBorrow hv hp ho _ _ | cyclicMutBorrow hv hp ho _ _
  | deadMutBorrow hv hp ho _ _ | deadShrBorrow hv hp ho _ _
  | virtualMutLoan hv hp ho _ _ | bot hv hp ho _ _ | cyclicResLoan hv hp ho _ _ =>
      subst hp ho
      intro Y hY
      cases Y with
      | nil => exact ⟨trivial, fun e T h => by simp at h⟩
      | cons e Y => simp [Value.FoldedSpineAlong] at hY

/-- A write strictly below a mutable borrow keeps its head. -/
theorem Write.mutBorrow_back {old x n : Value} {W : PathElems} (hw : Write old W x n)
    (hW : W ≠ []) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hn : n = .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    ∃ w₀, old = .mutBorrow ℓ α₀ α τ_p_0 τ_p w₀ := by
  cases hw with
  | base hp _ => exact absurd hp hW
  | derefMutBorrow hv _ ho _ =>
      subst hv
      rw [ho] at hn
      simp only [Value.mutBorrow.injEq] at hn
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hn
      exact ⟨_, rfl⟩
  | var _ _ ho _ | derefBox _ _ ho _ | cyclicMutBorrow _ _ ho _ | pinnedMutBorrow _ _ ho _
  | deadMutBorrow _ _ ho _ | deadShrBorrow _ _ ho _
  | virtualMutLoan _ _ ho _ | fakeMutLoan _ _ ho _ | bot _ _ ho _ | shrLoan _ _ ho _
  | activatedResBorrow _ _ ho _ | resLoan _ _ ho _ | activatedResLoan _ _ ho _
  | cyclicResLoan _ _ ho _ | fieldTuple _ _ _ ho _ | fieldAdt _ _ _ ho _ | fieldVariants _ _ _ ho _
  | ifThenElse _ _ ho _ =>
      rw [ho] at hn
      cases hn

/-- A write strictly below an ADT value goes through one of its fields and keeps its header. -/
theorem Write.adt_back {old x n : Value} {W : PathElems} (hw : Write old W x n) (hW : W ≠ [])
    {T : String} {m : Nat} {cons : Bool} {h : Option AdtHeader} {τs : List BC.Ty}
    {vs' : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hn : n = .adt T m cons h τs vs' ηs ζ φ) :
    ∃ (j : Nat) (σ σ' : Value) (S₂ : PathElems) (vs : List Value), W = .field j :: S₂ ∧
      old = .adt T m cons h τs vs ηs ζ φ ∧ vs[j]? = some σ ∧ vs' = vs.set j σ' ∧
      Write σ S₂ x σ' := by
  cases hw with
  | base hp _ => exact absurd hp hW
  | fieldAdt hv hi hp ho hw' =>
      subst hv hp
      rw [ho] at hn
      simp only [Value.adt.injEq] at hn
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hn
      exact ⟨_, _, _, _, _, rfl, rfl, hi, rfl, hw'⟩
  | var _ _ ho _ | derefBox _ _ ho _ | derefMutBorrow _ _ ho _ | cyclicMutBorrow _ _ ho _
  | deadMutBorrow _ _ ho _ | deadShrBorrow _ _ ho _
  | pinnedMutBorrow _ _ ho _ | virtualMutLoan _ _ ho _ | fakeMutLoan _ _ ho _ | bot _ _ ho _
  | shrLoan _ _ ho _ | activatedResBorrow _ _ ho _ | resLoan _ _ ho _ | activatedResLoan _ _ ho _
  | cyclicResLoan _ _ ho _ | fieldTuple _ _ _ ho _ | fieldVariants _ _ _ ho _ | ifThenElse _ _ ho _ =>
      rw [ho] at hn
      cases hn

/-- **Wrap-crossability pulls back across a leaf write** (round 22; the generalization of
    `Value.WrapCrossableAt.write_back`): the new node `x` opens no box/borrow/conditional path or
    folded spine (`hxB`, `hxS`), and is neither a folded ADT nor a mutable borrow (`hxK`, `hxM`).
    A borrow wrap-crossable after the write was one before, at the same path, with the same
    head. -/
theorem Value.WrapCrossableAt.write_back_leaf {root out x : Value} {W : PathElems}
    (hw : Write root W x out) (hxB : ∀ e Y, ¬ x.BoxBorrowIteAlong (e :: Y))
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxK : ∀ T n αs θ₀ τs vs ηs ζ φ, x ≠ .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hc : out.WrapCrossableAt D S) :
    ∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ root.WrapCrossableAt D S := by
  obtain ⟨Q, T, n, αs, θ₀, τs, vsc, ηs, ζ, φ, k, hk, R, P₂, rfl, hQ, hrK, hB, hT⟩ := hc
  obtain ⟨hQ₀, hQW⟩ := Value.FoldedSpineAlong.write_back hw hxS hQ
  obtain ⟨K', hK', hKR⟩ := hr.split
  obtain rfl := Read.det hK' hrK
  obtain ⟨u, hu, huR⟩ := Read.cons_iff.mp hKR
  simp only [Value.childAt] at hu
  have hu' : u = vsc[k] := ((List.getElem?_eq_some_iff.mp hu).2).symm
  subst hu'
  rcases hw.read_cases hrK with ⟨hdisj, hrK₀⟩ | ⟨S', hQS, hS'⟩ | ⟨S'', hWS, hne, old, hold, hwo⟩
  · rcases hw.read_cases hr with ⟨-, hr₀⟩ | ⟨S₃, hS₃, -⟩ | ⟨S₄, hS₄, -, -⟩
    · exact ⟨w, hr₀, Q, T, n, αs, θ₀, τs, vsc, ηs, ζ, φ, k, hk, R, P₂, rfl, hQ₀, hrK₀, hB, hT⟩
    · exfalso
      rcases List.append_eq_append_iff.mp hS₃ with ⟨a, hQa, -⟩ | ⟨c', hWc, -⟩
      · exact hdisj.2 ⟨a, hQa.symm⟩
      · exact hdisj.1 ⟨c', hWc.symm⟩
    · exact absurd ⟨PathElem.field k :: R ++ S₄, by rw [hS₄]; simp⟩ hdisj.2
  · exfalso
    cases S' with
    | nil => exact hxK _ _ _ _ _ _ _ _ _ (Read.det (.base rfl rfl) hS')
    | cons e S'' => exact hQW e S'' hQS
  · obtain ⟨j, σ, σ', S₂, vs₀, hS''e, rfl, hσ, rfl, hwσ⟩ := Write.adt_back hwo hne rfl
    have hk₀ : k < vs₀.length := by simpa using hk
    have hlen : j < vs₀.length := (List.getElem?_eq_some_iff.mp hσ).1
    by_cases hjk : j = k
    · subst hjk
      have he : (vs₀.set j σ')[j]'hk = σ' := by simp
      have hσe : vs₀[j]'hk₀ = σ := ((List.getElem?_eq_some_iff.mp hσ).2)
      rw [he] at hB huR
      obtain ⟨hB₀, hBW⟩ := Value.BoxBorrowIteAlong.write_back hwσ hxB hB
      have hread : ∃ w₀, Read σ R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) := by
        rcases hwσ.read_cases huR with ⟨-, h₀⟩ | ⟨S₃, hR, hn₃⟩ | ⟨S₄, -, hne₄, old', hold', hwo'⟩
        · exact ⟨w, h₀⟩
        · exfalso
          cases S₃ with
          | nil => exact hxM _ _ _ _ _ _ (Read.det (.base rfl rfl) hn₃)
          | cons e S₃ => exact hBW e (S₃ ++ .deref :: P₂) (by rw [hR]; simp)
        · obtain ⟨w₀, rfl⟩ := Write.mutBorrow_back hwo' hne₄ rfl
          exact ⟨w₀, hold'⟩
      obtain ⟨w₀, hR₀⟩ := hread
      refine ⟨w₀, hold.append (Read.cons_iff.mpr ⟨σ, by simp [Value.childAt, hσ], hR₀⟩),
        Q, T, n, αs, θ₀, τs, vs₀, ηs, ζ, φ, j, hk₀, R, P₂, rfl, hQ₀, hold, ?_,
        fun T_d hT' hk' => hT T_d hT' hk'⟩
      rw [hσe]
      exact hB₀
    · have he : (vs₀.set j σ')[k]'hk = vs₀[k]'hk₀ := by simp [hjk]
      rw [he] at hB huR
      refine ⟨w, hold.append (Read.cons_iff.mpr ⟨vs₀[k], by simp [Value.childAt, hk₀], huR⟩),
        Q, T, n, αs, θ₀, τs, vs₀, ηs, ζ, φ, k, hk₀, R, P₂, rfl, hQ₀, hold, hB,
        fun T_d hT' hk' => hT T_d hT' hk'⟩

/-- **Wrap-crossability pulls back across a `⊥` write**: a borrow wrap-crossable after the
    write was one before, at the same path, with the same head (only its content may differ). -/
theorem Value.WrapCrossableAt.write_back {root out c : Value} {τ_b : BC.Ty} {W : PathElems}
    (hw : Write root W (.bot (some c) τ_b) out) {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hc : out.WrapCrossableAt D S) :
    ∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ root.WrapCrossableAt D S :=
  Value.WrapCrossableAt.write_back_leaf hw
    (fun e Y h => by simp [Value.BoxBorrowIteAlong] at h)
    (fun e Y h => by simp [Value.FoldedSpineAlong] at h)
    (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h) hr hc

/-! ### Generic transports of P3 (for the threading, `reports/bc3-w1-r18.md`) -/

/-- **P3 for fewer tracked lifetimes**: a smaller live set and larger frozen sets.
    Prepared, unused (round 19, `reports/bc3-w1-r19.md`): to be wired by the
    `PreparedReorgFrameResult`/`OutcomeFrame` threading. -/
theorem Env.TrackedUncrossable.mono {L L' Φ Φ' : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedUncrossable D L Φ Ω) (hl : ∀ k, L' k ⊆ L k) (hΦ : ∀ k, Φ k ⊆ Φ' k) :
    Env.TrackedUncrossable D L' Φ' Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  refine h k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr ?_
  rcases htr with ⟨hl₀, hn⟩ | ⟨a, ha, hla, hn⟩
  · exact .inl ⟨hl k hl₀, fun hm => hn (hΦ k hm)⟩
  · exact .inr ⟨a, ha, hl k hla, fun hm => hn (hΦ k hm)⟩

/-- **P3 for a family tracking nothing** (round 23): every lifetime of `L k` is in `Φ k`. -/
theorem Env.TrackedUncrossable.of_untracked {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : ∀ k a, a ∈ L k → a ∈ Φ k) : Env.TrackedUncrossable D L Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w _ _ _ htr
  rcases htr with ⟨hl, hn⟩ | ⟨a, -, hl, hn⟩
  · exact absurd (h k α₀ hl) hn
  · exact absurd (h k a hl) hn

/-- **P3 depends only on the frames below the current one**: a step keeping them keeps it. -/
theorem Env.TrackedUncrossable.of_outFrames_eq {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} (h : Env.TrackedUncrossable D L Φ Ω) (hout : Ω'.outFrames = Ω.outFrames) :
    Env.TrackedUncrossable D L Φ Ω' := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
  cases k with
  | zero =>
      simp only [Function.iterate_zero, id] at ho hb
      have hge : Ω'.curFrame.bindings.length ≤ π.pos := ho
      have hb' := Env.outFrames_getElem?_of_ge hge
      rw [hb, hout] at hb'
      have hge₀ : Ω.curFrame.bindings.length ≤
          π.pos - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length :=
        Nat.le_add_left _ _
      have hb₀ := Env.outFrames_getElem?_of_ge hge₀
      rw [Nat.add_sub_cancel, hb'] at hb₀
      exact h 0 ⟨π.pos - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length, π.projs⟩
        x root ℓ α₀ α τ_p_0 τ_p w hge₀ hb₀.symm hr htr
  | succ k =>
      rw [Function.iterate_succ_apply, hout] at ho hb
      exact h (k + 1) π x root ℓ α₀ α τ_p_0 τ_p w
        (by rw [Function.iterate_succ_apply]; exact ho)
        (by rw [Function.iterate_succ_apply]; exact hb) hr htr

/-- **P3 for a family with fewer tracked lifetimes** (round 21): every lifetime tracked for
    `(L', Φ')` at depth `k` is tracked for `(L, Φ)` there. -/
theorem Env.TrackedUncrossable.tracked_mono {L L' Φ Φ' : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedUncrossable D L Φ Ω)
    (hm : ∀ k a, a ∈ L' k → a ∉ Φ' k → a ∈ L k ∧ a ∉ Φ k) :
    Env.TrackedUncrossable D L' Φ' Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  refine h k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr ?_
  rcases htr with ⟨hl₀, hn⟩ | ⟨a, ha, hla, hn⟩
  · exact .inl (hm k α₀ hl₀ hn)
  · exact .inr ⟨a, ha, hm k a hla hn⟩

/-- **P3 of the outer frames** (round 21): depth `k + 1` of `Ω` is depth `k` of `Ω.outFrames`. -/
theorem Env.TrackedUncrossable.outFrames {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedUncrossable D L Φ Ω) :
    Env.TrackedUncrossable D (fun k => L (k + 1)) (fun k => Φ (k + 1)) Ω.outFrames := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  exact h (k + 1) π x root ℓ α₀ α τ_p_0 τ_p w
    (by rw [Function.iterate_succ_apply]; exact hout)
    (by rw [Function.iterate_succ_apply]; exact hb) hr htr

/-- **P3 from depth 0 and the outer frames' P3** (round 21; the converse of
    `Env.TrackedUncrossable.outFrames`). -/
theorem Env.TrackedUncrossable.of_outFrames {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h₀ : ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Ω.OutsideCurFrame π → Ω.bindings[π.pos]? = some (.named x, root) →
      Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ((α₀ ∈ L 0 ∧ α₀ ∉ Φ 0) ∨ ∃ a, α = some a ∧ a ∈ L 0 ∧ a ∉ Φ 0) →
      ¬ root.WrapCrossableAt D π.projs)
    (h : Env.TrackedUncrossable D (fun k => L (k + 1)) (fun k => Φ (k + 1)) Ω.outFrames) :
    Env.TrackedUncrossable D L Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  cases k with
  | zero => exact h₀ π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  | succ k =>
      rw [Function.iterate_succ_apply] at hout hb
      exact h k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr

/-- **P3 across the return of a call body** (the P3 twin of `Env.KillCarry.callBodyReturn`;
    round 21): after the body's return and the frame pop, the caller's frames are the body's
    frames from depth 2 on (`hfin`, derived in `Env.KillCarry.callBodyReturn` from its premises
    `hrest_out`, `hr_out`, `hfin_out`). So the caller's depth `k` is the body's depth `k + 1`, with
    the call's reindexing of the tracked families (`hshift`, `hshiftΦ`).
    Prepared, unused (round 23): to be wired by the P3 threading. -/
theorem Env.TrackedUncrossable.callBodyReturn {L L_b Φ Φ_b : Nat → Finset Lifetime}
    {Ω_b₀ Ω'' : Env} (hbody : Env.TrackedUncrossable D L_b Φ_b Ω_b₀)
    (hfin : Ω''.outFrames = Ω_b₀.outFrames.outFrames) (hshift : ∀ k, L k ⊆ L_b (k + 1))
    (hshiftΦ : ∀ k, ∀ a ∈ L k, a ∈ Φ_b (k + 1) ↔ a ∈ Φ k) :
    Env.TrackedUncrossable D L Φ Ω'' :=
  (hbody.outFrames.of_outFrames_eq hfin).tracked_mono fun k a ha hn =>
    ⟨hshift k ha, fun hb => hn ((hshiftΦ k a ha).mp hb)⟩

/-- **P3 at the entry of a call body, from depth 1 on** (round 21): the body's depth `k + 1` is
    the caller's depth `k` (`he_out`, `hargs_out`, as in `Env.KillCarry.callBodyReturn`). Depth 0
    (the caller's own frame) is the premise `h₀`: vacuous by trackedness once `Φ_b 0` contains
    every initial lifetime and view of a borrow of the caller's environment (`Env.AvoidsHard`,
    and the planned `AvoidsView`; `reports/bc3-w1-r20.md` §5).
    Prepared, unused (round 23): to be wired by the P3 threading. -/
theorem Env.TrackedUncrossable.callEntry {L L_b Φ Φ_b : Nat → Finset Lifetime}
    {Ω Ω_args Ω_e : Env} (hcaller : Env.TrackedUncrossable D L Φ Ω)
    (hargs_out : Ω_args.outFrames = Ω.outFrames) (he_out : Ω_e.outFrames = Ω_args)
    (hentry : ∀ k a, a ∈ L_b (k + 1) → a ∉ Φ_b (k + 1) → a ∈ L k ∧ a ∉ Φ k)
    (h₀ : ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Ω_e.OutsideCurFrame π → Ω_e.bindings[π.pos]? = some (.named x, root) →
      Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ((α₀ ∈ L_b 0 ∧ α₀ ∉ Φ_b 0) ∨ ∃ a, α = some a ∧ a ∈ L_b 0 ∧ a ∉ Φ_b 0) →
      ¬ root.WrapCrossableAt D π.projs) :
    Env.TrackedUncrossable D L_b Φ_b Ω_e := by
  refine Env.TrackedUncrossable.of_outFrames h₀ ?_
  rw [he_out]
  exact (hcaller.of_outFrames_eq hargs_out).tracked_mono fun k a ha hn => hentry k a ha hn

/-- **BoxBorrowAlong paths pull back across a node rewrite** whose new node's paths are the old one's
    (`hx`); the general form of `Value.BoxBorrowAlong.write_back`. -/
theorem Value.BoxBorrowAlong.write_back_same {v u x v' : Value} {W : PathElems}
    (hr : Read v W u) (hw : Write v W x v') (hx : ∀ Y, x.BoxBorrowAlong Y → u.BoxBorrowAlong Y) :
    ∀ {Y : PathElems}, v'.BoxBorrowAlong Y → v.BoxBorrowAlong Y := by
  induction hw generalizing u with
  | base hp ho =>
      subst hp ho
      obtain rfl := Read.det hr (.base rfl rfl)
      exact fun hY => hx _ hY
  | derefBox hv hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | deref =>
              have h₁ := ih hr' hx (by simpa [Value.BoxBorrowAlong] using hY)
              simpa [Value.BoxBorrowAlong] using h₁
          | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at hY
  | derefMutBorrow hv hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | deref =>
              have h₁ := ih hr' hx (by simpa [Value.BoxBorrowAlong] using hY)
              simpa [Value.BoxBorrowAlong] using h₁
          | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at hY
  | @fieldTuple _ _ _ v_i v_i' vs i _ _ hv hi hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hi, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | field j =>
              obtain ⟨w, hw', hY'⟩ := hY
              by_cases hj : j = i
              · subst hj
                have hlt : j < vs.length := (List.getElem?_eq_some_iff.mp hi).1
                rw [List.getElem?_set_self hlt] at hw'
                cases hw'
                exact ⟨_, hi, ih hr' hx hY'⟩
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hw'
                exact ⟨w, hw', hY'⟩
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.BoxBorrowAlong] at hY
  | var hv hp ho _ _ | pinnedMutBorrow hv hp ho _ _ | cyclicMutBorrow hv hp ho _ _
  | deadMutBorrow hv hp ho _ _ | deadShrBorrow hv hp ho _ _
  | virtualMutLoan hv hp ho _ _ | fakeMutLoan hv hp ho _ _ | bot hv hp ho _ _
  | shrLoan hv hp ho _ _ | activatedResBorrow hv hp ho _ _ | resLoan hv hp ho _ _
  | activatedResLoan hv hp ho _ _ | cyclicResLoan hv hp ho _ _ | ifThenElse hv hp ho _ _
  | fieldAdt hv _ hp ho _ _ | fieldVariants hv _ hp ho _ _ =>
      subst hp ho
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y => simp [Value.BoxBorrowAlong] at hY
/-- **BoxBorrowIteAlong paths pull back across a node rewrite** whose new node's paths are the old one's
    (`hx`); the general form of `Value.BoxBorrowIteAlong.write_back`. -/
theorem Value.BoxBorrowIteAlong.write_back_same {v u x v' : Value} {W : PathElems}
    (hr : Read v W u) (hw : Write v W x v') (hx : ∀ Y, x.BoxBorrowIteAlong Y → u.BoxBorrowIteAlong Y) :
    ∀ {Y : PathElems}, v'.BoxBorrowIteAlong Y → v.BoxBorrowIteAlong Y := by
  induction hw generalizing u with
  | base hp ho =>
      subst hp ho
      obtain rfl := Read.det hr (.base rfl rfl)
      exact fun hY => hx _ hY
  | derefBox hv hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | deref =>
              have h₁ := ih hr' hx (by simpa [Value.BoxBorrowIteAlong] using hY)
              simpa [Value.BoxBorrowIteAlong] using h₁
          | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at hY
  | derefMutBorrow hv hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | deref =>
              have h₁ := ih hr' hx (by simpa [Value.BoxBorrowIteAlong] using hY)
              simpa [Value.BoxBorrowIteAlong] using h₁
          | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at hY
  | @fieldTuple _ _ _ v_i v_i' vs i _ _ hv hi hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hi, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | field j =>
              obtain ⟨w, hw', hY'⟩ := hY
              by_cases hj : j = i
              · subst hj
                have hlt : j < vs.length := (List.getElem?_eq_some_iff.mp hi).1
                rw [List.getElem?_set_self hlt] at hw'
                cases hw'
                exact ⟨_, hi, ih hr' hx hY'⟩
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hw'
                exact ⟨w, hw', hY'⟩
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.BoxBorrowIteAlong] at hY
  | var hv hp ho _ _ | pinnedMutBorrow hv hp ho _ _ | cyclicMutBorrow hv hp ho _ _
  | deadMutBorrow hv hp ho _ _ | deadShrBorrow hv hp ho _ _
  | virtualMutLoan hv hp ho _ _ | bot hv hp ho _ _ | cyclicResLoan hv hp ho _ _
  | fieldAdt hv _ hp ho _ _ | fieldVariants hv _ hp ho _ _ =>
      subst hp ho
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y => simp [Value.BoxBorrowIteAlong] at hY
  | shrLoan hv hp ho _ ih | fakeMutLoan hv hp ho _ ih | activatedResBorrow hv hp ho _ ih
  | activatedResLoan hv hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | loan =>
              have h₁ := ih hr' hx (by simpa [Value.BoxBorrowIteAlong] using hY)
              simpa [Value.BoxBorrowIteAlong] using h₁
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at hY
  | @resLoan _ _ _ _ _ res _ _ _ _ _ _ _ _ _ _ _ hv hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | loan =>
              cases res with
              | true =>
                  have h₁ := ih hr' hx (by simpa [Value.BoxBorrowIteAlong] using hY)
                  simpa [Value.BoxBorrowIteAlong] using h₁
              | false => simp [Value.BoxBorrowIteAlong] at hY
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at hY
  | ifThenElse hv hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | ifThenElse =>
              have h₁ := ih hr' hx (by simpa [Value.BoxBorrowIteAlong] using hY)
              simpa [Value.BoxBorrowIteAlong] using h₁
          | deref | loan | bot | var | cycle | field _ => simp [Value.BoxBorrowIteAlong] at hY


/-- **FoldedSpineAlong paths pull back across a node rewrite** whose new node's paths are the old one's
    (`hx`); the general form of `Value.FoldedSpineAlong.write_back`. -/
theorem Value.FoldedSpineAlong.write_back_same {v u x v' : Value} {W : PathElems}
    (hr : Read v W u) (hw : Write v W x v') (hx : ∀ Y, x.FoldedSpineAlong Y → u.FoldedSpineAlong Y) :
    ∀ {Y : PathElems}, v'.FoldedSpineAlong Y → v.FoldedSpineAlong Y := by
  induction hw generalizing u with
  | base hp ho =>
      subst hp ho
      obtain rfl := Read.det hr (.base rfl rfl)
      exact fun hY => hx _ hY
  | derefBox hv hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | deref =>
              have h₁ := ih hr' hx (by simpa [Value.FoldedSpineAlong] using hY)
              simpa [Value.FoldedSpineAlong] using h₁
          | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | derefMutBorrow hv hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | deref =>
              have h₁ := ih hr' hx (by simpa [Value.FoldedSpineAlong] using hY)
              simpa [Value.FoldedSpineAlong] using h₁
          | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | fakeMutLoan hv hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | loan =>
              have h₁ := ih hr' hx (by simpa [Value.FoldedSpineAlong] using hY)
              simpa [Value.FoldedSpineAlong] using h₁
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | shrLoan hv hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | loan =>
              have h₁ := ih hr' hx (by simpa [Value.FoldedSpineAlong] using hY)
              simpa [Value.FoldedSpineAlong] using h₁
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | activatedResBorrow hv hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | loan =>
              have h₁ := ih hr' hx (by simpa [Value.FoldedSpineAlong] using hY)
              simpa [Value.FoldedSpineAlong] using h₁
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | activatedResLoan hv hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | loan =>
              have h₁ := ih hr' hx (by simpa [Value.FoldedSpineAlong] using hY)
              simpa [Value.FoldedSpineAlong] using h₁
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | ifThenElse hv hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | ifThenElse =>
              have h₁ := ih hr' hx (by simpa [Value.FoldedSpineAlong] using hY)
              simpa [Value.FoldedSpineAlong] using h₁
          | deref | loan | bot | var | cycle | field _ => simp [Value.FoldedSpineAlong] at hY
  | @resLoan _ _ _ _ _ res _ _ _ _ _ _ _ _ _ _ _ hv hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | loan =>
              cases res with
              | true =>
                  have h₁ := ih hr' hx (by simpa [Value.FoldedSpineAlong] using hY)
                  simpa [Value.FoldedSpineAlong] using h₁
              | false => simp [Value.FoldedSpineAlong] at hY
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | @fieldTuple _ _ _ v_i v_i' vs i _ _ hv hi hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hi, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | field j =>
              obtain ⟨w, hw', hY'⟩ := hY
              by_cases hj : j = i
              · subst hj
                have hlt : j < vs.length := (List.getElem?_eq_some_iff.mp hi).1
                rw [List.getElem?_set_self hlt] at hw'
                cases hw'
                exact ⟨_, hi, ih hr' hx hY'⟩
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hw'
                exact ⟨w, hw', hY'⟩
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | @fieldAdt _ _ _ v_i v_i' _ _ _ _ _ vs _ _ _ i _ _ hv hi hp ho _ ih
  | @fieldVariants _ _ _ v_i v_i' _ _ _ vs _ i _ _ hv hi hp ho _ ih =>
      subst hv hp ho
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hi, Option.some.injEq] at hc
      subst hc
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y =>
          cases e with
          | field j =>
              obtain ⟨w, hw', hY'⟩ := hY
              by_cases hj : j = i
              · subst hj
                have hlt : j < vs.length := (List.getElem?_eq_some_iff.mp hi).1
                rw [List.getElem?_set_self hlt] at hw'
                cases hw'
                exact ⟨_, hi, ih hr' hx hY'⟩
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hw'
                exact ⟨w, hw', hY'⟩
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  | var hv hp ho _ _ | pinnedMutBorrow hv hp ho _ _ | cyclicMutBorrow hv hp ho _ _
  | deadMutBorrow hv hp ho _ _ | deadShrBorrow hv hp ho _ _
  | virtualMutLoan hv hp ho _ _ | bot hv hp ho _ _ | cyclicResLoan hv hp ho _ _ =>
      subst hp ho
      intro Y hY
      cases Y with
      | nil => trivial
      | cons e Y => simp [Value.FoldedSpineAlong] at hY

/-- **A borrow read after a same-children node rewrite was read before** at the same path, with
    the same head except possibly its view when the rewritten node is the borrow itself. -/
theorem Write.mutBorrow_read_back_same {root out u x : Value} {W : PathElems}
    (hold : Read root W u) (hw : Write root W x out) (hc : ∀ e, x.childAt e = u.childAt e)
    (hM : ∀ ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ α₁, u = .mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w)
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ α₁ w₀, Read root S (.mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w₀) ∧ (α₁ = α ∨ S = W) := by
  rcases hw.read_cases hr with ⟨-, h₀⟩ | ⟨S₃, rfl, hn⟩ | ⟨S₄, -, hne, old, hold', hwo⟩
  · exact ⟨α, w, h₀, .inl rfl⟩
  · cases S₃ with
    | nil =>
        obtain rfl := Read.det hn (.base rfl rfl)
        obtain ⟨α₁, rfl⟩ := hM ℓ α₀ α τ_p_0 τ_p w rfl
        exact ⟨α₁, w, by simpa using hold, .inr (by simp)⟩
    | cons e T =>
        obtain ⟨c, hce, hcT⟩ := Read.cons_iff.mp hn
        rw [hc e] at hce
        exact ⟨α, w, hold.append (Read.cons_iff.mpr ⟨c, hce, hcT⟩), .inl rfl⟩
  · obtain ⟨w₀, rfl⟩ := Write.mutBorrow_back hwo hne rfl
    exact ⟨α, w₀, hold', .inl rfl⟩

/-- **Wrap-crossability pulls back across a same-children node rewrite** (`Value.RlSame`'s pin
    and view change, and the leaf steps of the fold pass): the twin of
    `Value.WrapCrossableAt.write_back` for a rewrite `u ↦ x` keeping the children, whose new
    paths and folded headers are the old ones (`hB`, `hS`, `hK`). -/
theorem Value.WrapCrossableAt.write_back_same {root out u x : Value} {W : PathElems}
    (hold : Read root W u) (hw : Write root W x out) (hc : ∀ e, x.childAt e = u.childAt e)
    (hB : ∀ Y, x.BoxBorrowIteAlong Y → u.BoxBorrowIteAlong Y)
    (hS : ∀ Y, x.FoldedSpineAlong Y → u.FoldedSpineAlong Y)
    (hK : ∀ T n αs' θ₀' τs vs ηs ζ φ, x = .adt T n false (some (αs', θ₀')) τs vs ηs ζ φ →
      ∃ αs θ₀, u = .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
    {S : PathElems} (hcr : out.WrapCrossableAt D S) : root.WrapCrossableAt D S := by
  obtain ⟨Q, T, n, αs, θ₀, τs, vsc, ηs, ζ, φ, k, hk, R, P₂, rfl, hQ, hrK, hB', hT⟩ := hcr
  have hQ₀ := Value.FoldedSpineAlong.write_back_same hold hw hS hQ
  rcases hw.read_cases hrK with ⟨-, hrK₀⟩ | ⟨S', hQS, hn⟩ | ⟨S'', hWS, hne, old, hold', hwo⟩
  · exact ⟨Q, T, n, αs, θ₀, τs, vsc, ηs, ζ, φ, k, hk, R, P₂, rfl, hQ₀, hrK₀, hB', hT⟩
  · subst hQS
    cases S' with
    | nil =>
        /- the rewritten node is the fold: only its header's lifetime arguments may change, and
           the `⊥` skeleton of its field types does not depend on them -/
        obtain rfl := Read.det hn (.base rfl rfl)
        obtain ⟨αs₀, θ₀₀, rfl⟩ := hK _ _ _ _ _ _ _ _ _ rfl
        refine ⟨W ++ [], T, n, αs₀, θ₀₀, τs, vsc, ηs, ζ, φ, k, hk, R, P₂, rfl, hQ₀,
          by simpa using hold, hB', fun T_d hT' hk' => ?_⟩
        have hk'' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
          simpa [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl] using hk'
        obtain ⟨A, hA⟩ := hT T_d hT' hk''
        exact BC.TypeDecl.fieldTypes_structAtI_lfts hk'' hk' hA
    | cons e T' =>
        obtain ⟨c, hce, hcT⟩ := Read.cons_iff.mp hn
        rw [hc e] at hce
        exact ⟨W ++ e :: T', T, n, αs, θ₀, τs, vsc, ηs, ζ, φ, k, hk, R, P₂, rfl, hQ₀,
          hold.append (Read.cons_iff.mpr ⟨c, hce, hcT⟩), hB', hT⟩
  · obtain ⟨j, σ, σ', S₂, vs₀, rfl, rfl, hσ, rfl, hwσ⟩ := Write.adt_back hwo hne rfl
    have hk₀ : k < vs₀.length := by simpa using hk
    subst hWS
    obtain ⟨m, hm, hmu⟩ := hold.split
    obtain rfl := Read.det hm hold'
    obtain ⟨σ₁, hσ₁, hσu⟩ := Read.cons_iff.mp hmu
    simp only [Value.childAt, hσ, Option.some.injEq] at hσ₁
    subst hσ₁
    by_cases hjk : j = k
    · subst hjk
      have he : (vs₀.set j σ')[j]'hk = σ' := by simp
      have hσe : vs₀[j]'hk₀ = σ := (List.getElem?_eq_some_iff.mp hσ).2
      rw [he] at hB'
      refine ⟨Q, T, n, αs, θ₀, τs, vs₀, ηs, ζ, φ, j, hk₀, R, P₂, rfl, hQ₀, hold', ?_,
        fun T_d hT' hk' => hT T_d hT' hk'⟩
      rw [hσe]
      exact Value.BoxBorrowIteAlong.write_back_same hσu hwσ hB hB'
    · have he : (vs₀.set j σ')[k]'hk = vs₀[k]'hk₀ := by simp [hjk]
      rw [he] at hB'
      exact ⟨Q, T, n, αs, θ₀, τs, vs₀, ηs, ζ, φ, k, hk₀, R, P₂, rfl, hQ₀, hold', hB',
        fun T_d hT' hk' => hT T_d hT' hk'⟩

/-- **P3 across a same-children node rewrite that may change a fold's lifetime arguments**
    (round 21; w3's outer LOWER cascade steps, `reports/bc3-w3-r20.md` §3): as
    `Env.TrackedUncrossable.envWrite_same`, with `hK` weakened to: a folded node of the new value
    is the old one up to its header's lifetime arguments and layout annotation. The `⊥` skeleton
    of a field type does not depend on the lifetime arguments
    (`BC.TypeDecl.fieldTypes_structAtI_lfts`). The pin, the view change and the leaf steps of
    the fold pass, when a borrow whose view the rewrite changes is tracked only if it was
    (`hview`). The env-level twin of `Env.TrackedUncrossable.postWrapStep`. -/
theorem Env.TrackedUncrossable.envWrite_sameH {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {u x : Value} (hP3 : Env.TrackedUncrossable D L Φ Ω)
    (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω') (hc : ∀ e, x.childAt e = u.childAt e)
    (hB : ∀ Y, x.BoxBorrowAlong Y → u.BoxBorrowAlong Y)
    (hS : ∀ Y, x.FoldedSpineAlong Y → u.FoldedSpineAlong Y)
    (hK : ∀ T n αs' θ₀' τs vs ηs ζ φ, x = .adt T n false (some (αs', θ₀')) τs vs ηs ζ φ →
      ∃ αs θ₀, u = .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
    (hM : ∀ ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ α₁, u = .mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w)
    (hview : ∀ (k : Nat) (ℓ : LoanId) (α₀ : Lifetime) (α α₁ : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      u = .mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w → (∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) →
      (α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α₁ = some a ∧ a ∈ L k ∧ a ∉ Φ k) :
    Env.TrackedUncrossable D L Φ Ω' := by
  have hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω :=
    Call.EnvWrite.outOffset_eq hw
  obtain ⟨p, W⟩ := π
  cases hw with
  | @base root out hl hwr hΩ =>
  cases hr with
  | base hl' hrd =>
  rw [hl] at hl'
  cases hl'
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  have hbs : (Ω.update p out).bindings = Ω.bindings.set p (b, out) :=
    Env.bindings_update Ω p out hget
  intro d π x' root' ℓ α₀ α τ_p_0 τ_p w ho hb hrr htr hcr
  have hcur : (Env.outFrames^[d] (Ω.update p out)).curFrame.bindings.length =
      (Env.outFrames^[d] Ω).curFrame.bindings.length := by
    have h₁ := Call.Env.outOffset_succ_iterate d (Ω.update p out)
    have h₂ := Call.Env.outOffset_succ_iterate d Ω
    rw [hoff, hoff] at h₁
    omega
  have ho' : (Env.outFrames^[d] Ω).OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hcur]
    exact ho
  rw [Env.iterate_outFrames_getElem?, hoff, hbs] at hb
  by_cases hj : Call.Env.outOffset d Ω + π.pos = p
  · rw [hj, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hcr₀ := Value.WrapCrossableAt.write_back_same hrd hwr hc
      (Value.boxBorrowIteAlong_of_same hc hB hS) hS hK hcr
    obtain ⟨α₁, w₀, hr₀, hα⟩ := Write.mutBorrow_read_back_same hrd hwr hc hM hrr
    have hb₀ : (Env.outFrames^[d] Ω).bindings[π.pos]? = some (.named x', root₀) := by
      rw [Env.iterate_outFrames_getElem?, hj]
      exact hget
    refine hP3 d π x' root₀ ℓ α₀ α₁ τ_p_0 τ_p w₀ ho' hb₀ hr₀ ?_ hcr₀
    rcases hα with rfl | hSW
    · exact htr
    · rcases htr with h₀ | ⟨a, ha, hla, hn⟩
      · exact .inl h₀
      · change π.projs = W at hSW
        have hux : x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w := Read.det hwr.readback (hSW ▸ hrr)
        obtain ⟨α₂, hu⟩ := hM _ _ _ _ _ _ hux
        have h₂ : Value.mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w₀ = u := Read.det (hSW ▸ hr₀) hrd
        rw [hu] at h₂
        simp only [Value.mutBorrow.injEq] at h₂
        obtain ⟨-, -, rfl, -, -, rfl⟩ := h₂
        exact hview d ℓ α₀ α α₁ τ_p_0 τ_p w₀ hux hu ⟨a, ha, hla, hn⟩
  · rw [List.getElem?_set_ne (Ne.symm hj)] at hb
    refine hP3 d π x' root' ℓ α₀ α τ_p_0 τ_p w ho' ?_ hrr htr hcr
    rw [Env.iterate_outFrames_getElem?]
    exact hb

/-- **P3 across a same-children node rewrite** (the pin, the view change and the leaf steps of
    the fold pass), when a borrow whose view the rewrite changes is tracked only if it was
    (`hview`). The env-level twin of `Env.TrackedUncrossable.postWrapStep`. -/
theorem Env.TrackedUncrossable.envWrite_same {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {u x : Value} (hP3 : Env.TrackedUncrossable D L Φ Ω)
    (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω') (hc : ∀ e, x.childAt e = u.childAt e)
    (hB : ∀ Y, x.BoxBorrowAlong Y → u.BoxBorrowAlong Y)
    (hS : ∀ Y, x.FoldedSpineAlong Y → u.FoldedSpineAlong Y)
    (hK : ∀ T n h τs vs ηs ζ φ, x = .adt T n false h τs vs ηs ζ φ → u = x)
    (hM : ∀ ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ α₁, u = .mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w)
    (hview : ∀ (k : Nat) (ℓ : LoanId) (α₀ : Lifetime) (α α₁ : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      u = .mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w → (∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) →
      (α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α₁ = some a ∧ a ∈ L k ∧ a ∉ Φ k) :
    Env.TrackedUncrossable D L Φ Ω' :=
  hP3.envWrite_sameH hr hw hc hB hS
    (fun T n αs' θ₀' τs vs ηs ζ φ he => ⟨αs', θ₀', (hK T n _ τs vs ηs ζ φ he).trans he⟩) hM hview

/-- **P3 across a leaf write** (round 22; the End phase's kill and cyclic steps): the env-level
    form of `Value.WrapCrossableAt.write_back_leaf`. -/
theorem Env.TrackedUncrossable.envWrite_leaf {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {x : Value} (hP3 : Env.TrackedUncrossable D L Φ Ω)
    (hw : EnvWrite Ω π x Ω') (hxB : ∀ e Y, ¬ x.BoxBorrowIteAlong (e :: Y))
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxK : ∀ T n αs θ₀ τs vs ηs ζ φ, x ≠ .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.TrackedUncrossable D L Φ Ω' := by
  have hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω :=
    Call.EnvWrite.outOffset_eq hw
  obtain ⟨p, W⟩ := π
  cases hw with
  | @base root out hl hwr hΩ =>
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  have hbs : (Ω.update p out).bindings = Ω.bindings.set p (b, out) :=
    Env.bindings_update Ω p out hget
  intro d π x' root' ℓ α₀ α τ_p_0 τ_p w ho hb hrr htr hcr
  have hcur : (Env.outFrames^[d] (Ω.update p out)).curFrame.bindings.length =
      (Env.outFrames^[d] Ω).curFrame.bindings.length := by
    have h₁ := Call.Env.outOffset_succ_iterate d (Ω.update p out)
    have h₂ := Call.Env.outOffset_succ_iterate d Ω
    rw [hoff, hoff] at h₁
    omega
  have ho' : (Env.outFrames^[d] Ω).OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hcur]
    exact ho
  rw [Call.Env.iterate_outFrames_getElem?, hoff, hbs] at hb
  by_cases hj : π.pos + Call.Env.outOffset d Ω = p
  · rw [hj, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨w₀, hr₀, hcr₀⟩ := Value.WrapCrossableAt.write_back_leaf hwr hxB hxS hxK hxM hrr hcr
    refine hP3 d π x' root₀ ℓ α₀ α τ_p_0 τ_p w₀ ho' ?_ hr₀ htr hcr₀
    rw [Call.Env.iterate_outFrames_getElem?, hj]
    exact hget
  · rw [List.getElem?_set_ne (Ne.symm hj)] at hb
    refine hP3 d π x' root' ℓ α₀ α τ_p_0 τ_p w ho' ?_ hrr htr hcr
    rw [Call.Env.iterate_outFrames_getElem?]
    exact hb


/-- **P3 across a `⊥` insertion** (the wrap of the fold pass and of the post-phase walk): the
    env-level form of `Value.WrapCrossableAt.write_back`. Round m83I: no user since the End-exit
    P3D threading is deleted; kept as the template of its P3-X / TU-D twins. -/
theorem Env.TrackedUncrossable.envWrite_bot {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {c : Value} {τ_b : BC.Ty} (hP3 : Env.TrackedUncrossable D L Φ Ω)
    (hw : EnvWrite Ω π (.bot (some c) τ_b) Ω') : Env.TrackedUncrossable D L Φ Ω' :=
  hP3.envWrite_leaf hw (fun e Y h => by simp [Value.BoxBorrowIteAlong] at h)
    (fun e Y h => by simp [Value.FoldedSpineAlong] at h)
    (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)

/-- **P3 across a leaf step of the fold pass** (the leaf-step twin of
    `Value.WrapCrossableAt.write_back`, prepared for `fold_pass_leaf`, `reports/bc3-w1-r18.md`
    part 2): a rewrite `u ↦ u'` at `P` inside field `k` of a folded value read at `Q`, keeping
    the children (`hc`), whose new node is not a mutable borrow (`hM`), opens no box/borrow path
    or folded spine the old one did not (`hB`, `hS`) and is a folded ADT only as the old one
    (`hK`). These are exactly `Env.LeafStepAtDepthF`'s `childAt` and non-borrow conjuncts plus
    three shape facts, which the leaf kinds must supply.
    Prepared, unused (round 19): every leaf step the fold pass takes (P-RELAX, P-DEMOTE,
    P-RETYPE's raise) is of the current frame, where P3 is kept by
    `Env.TrackedUncrossable.of_outFrames_eq` (`fold_pass_leaf`). P-DEMOTE and the raise satisfy
    the shape facts; P-RELAX (a nested header change) fails `hK`. -/
theorem Env.TrackedUncrossable.leafAt {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out : Value} {Q P : PathElems} {T : String} {n : Nat} {cons : Bool}
    {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {u u' f' : Value}
    (hP3 : Env.TrackedUncrossable D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hrK : Read root Q (.adt T n cons h τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n cons h τs (vs.set k f') ηs ζ φ) out)
    (hru : Read vs[k] P u) (hwu : Write vs[k] P u' f')
    (hc : ∀ e, u'.childAt e = u.childAt e)
    (hB : ∀ Y, u'.BoxBorrowAlong Y → u.BoxBorrowAlong Y)
    (hS : ∀ Y, u'.FoldedSpineAlong Y → u.FoldedSpineAlong Y)
    (hK : ∀ T n h τs vs ηs ζ φ, u' = .adt T n false h τs vs ηs ζ φ → u = u')
    (hM : ∀ ℓ α₀ α τ_p_0 τ_p w, u' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.TrackedUncrossable D L Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, Q ++ .field k :: P⟩ u :=
    .base hl (hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hru⟩))
  have hw : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ u' (Ω.update i out) :=
    .base hl (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwu) hwK) rfl
  exact hP3.envWrite_same hr hw hc hB hS hK (fun ℓ α₀ α τ_p_0 τ_p w he => absurd he (hM _ _ _ _ _ _))
    (fun _ ℓ α₀ α _ τ_p_0 τ_p w he => absurd he (hM _ _ _ _ _ _))

end BorrowCheck.LLBCA

end
