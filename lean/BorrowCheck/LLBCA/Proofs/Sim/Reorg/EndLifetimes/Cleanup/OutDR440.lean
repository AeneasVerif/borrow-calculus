module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FoldedFieldsAtEmpty
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DeadGood403
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LandingSiteAbs

/-!
# OUT-DR: the failing crossing of an ungated DEAD-RIGHT-F (round m440B)

`reports/bc3-wB-m440.md`; plan OUT-DR of `reports/bc3-wI-m429.md` (cp. 3–5).

A DEAD-RIGHT-F step (`Env.FoldDeadRightAt`) whose gate (`Env.DrStepGated_m20w3`, G-SEM, G-LS of
round m440B) fails has a failing crossing IN ITS OWN FIELD (`Env.drCrossFail_m440B`): a mutable
borrow crossed by the step's loan-spine path inside the field `k` of the fold `K` at `Q`, selected
by the gate at `Q`, whose content loses a typing at its promise. The gate's other loan-spine
decompositions cross the same borrows (a loan spine crosses no folded value, so a decomposition
reaching a borrow inside `K`'s field is anchored at `K` itself), or borrows above `K`, whose content
changes only inside the folded `K` and keeps its BC view (`Value.toBC_fold_content`), or no changed
borrow at all. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m440B): **the failing crossing of a DEAD-RIGHT-F step in its own field**:
    a mutable borrow `MB(ℓ, α₀, α, τ_p_0, τ_p, w)` read at `P₁` in the field `vs[k]` (content `w'`
    after the step, in the new field `f'`), crossed by the step's path `P = P₁ ++ deref :: P₂`,
    selected by the gate at the anchor `⟨i, Q⟩`, whose content is typed at its promise in some
    `G ≥ Γ^Ω` where the new content is not. -/
def Env.DrCrossFail_m440B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω : Env) (i : Nat) (root : Value) (Q : PathElems)
    (v f' : Value) (P : PathElems) : Prop :=
  ∃ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w w' : Value), P = P₁ ++ .deref :: P₂ ∧
    Read v P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
    (Env.WalkGate D Γ Tr Ω i root Q α₀ α ∨ Env.DrMemberSel_m294A Γ Ω i α₀ α) ∧
    ∃ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ Ω) G ∧ HasType D Δ G ∅ w τ_p ∧
      ¬ HasType D Δ G ∅ w' τ_p

/-- `PathElems.toBCS` keeps the length (round m440B). -/
theorem PathElems.toBCS_length_m440B : ∀ (P : PathElems), (PathElems.toBCS P).length = P.length
  | [] => rfl
  | e :: P => by
      cases e with
      | field i => simp only [PathElems.toBCS, List.length_cons, PathElems.toBCS_length_m440B P]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp only [PathElems.toBCS, List.length_cons, PathElems.toBCS_length_m440B P]

/-- The update of a binding is injective in the new value (round m440B). -/
theorem Env.update_inj_m440B {Ω : Env} {i : Nat} {b : BC.Binder} {v₀ out out' : Value}
    (hget : Ω.bindings[i]? = some (b, v₀)) (h : Ω.update i out = Ω.update i out') :
    out = out' := by
  have h₁ := congrArg (fun E : Env => E.bindings[i]?) h
  simp only [Env.bindings_update Ω i out hget, Env.bindings_update Ω i out' hget] at h₁
  have hi : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [List.getElem?_set_self hi, List.getElem?_set_self hi] at h₁
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h₁
  exact h₁

/-- Two prefixes of one list are comparable (round m440B). -/
theorem List.prefix_or_prefix_m440B {α : Type} {l₁ l₂ l : List α} (h₁ : l₁ <+: l)
    (h₂ : l₂ <+: l) : l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  rcases Nat.le_total l₁.length l₂.length with h | h
  · exact .inl (List.prefix_of_prefix_length_le h₁ h₂ h)
  · exact .inr (List.prefix_of_prefix_length_le h₂ h₁ h)

/-- A mutable borrow has no child but its content (round m440B). -/
theorem Value.childAt_mutBorrow_m440B {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w c : Value} {e : PathElem}
    (h : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).childAt e = some c) : e = .deref ∧ c = w := by
  cases e with
  | deref =>
      simp only [Value.childAt, Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩
  | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

/-- **The gate's failure is a failing crossing in the step's own field** (round m440B, with G-SEM,
    G-IFHC and G-LS): from `¬ Env.DrStepGated_m20w3` at the step `Ω ⟶ Ω.update i out` written at
    the loan spine `P` of the field `k` of the fold `K` at `Q`, the failing crossing is one of the
    step's own (`Env.DrCrossFail_m440B` at `⟨i, Q⟩`, field `k`, path `P`). Every other
    decomposition `(Q', k', P')` of the same write crosses (i) a borrow off the written path,
    unchanged; (ii) a borrow above `K`, whose content changes only inside the folded `K`
    (`Write.toBC_congr`, `Value.toBC_fold_content`: same BC view); or (iii) a borrow inside `K`'s
    field, where `Q' = Q` (a loan spine crosses no folded value,
    `Value.LoanSpineAlong.notFolded_prefix`); a decomposition strictly below the written node
    would turn the rewritten borrow into a borrow, not a dead borrow. -/
theorem Env.drCrossFail_m440B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω : Env} {i : Nat} {x : String} {root out : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems}
    {f' C nd : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out)
    (hP : vs[k].LoanSpineAlong false P) (hrC : Read vs[k] P C) (hwP : Write vs[k] P nd f')
    (hhead : ∀ (e : PathElem) (R : PathElems) (nd' c' : Value), Write C (e :: R) nd' c' →
      c' ≠ nd)
    (hng : ¬ Env.DrStepGated_m20w3 D Δ Γ Tr Ω i (Ω.update i out)) :
    Env.DrCrossFail_m440B D Δ Γ Tr Ω i root Q vs[k] f' P := by
  by_contra hnf
  apply hng
  intro x' root' out' Q' T' n' αs' θ₀' τs' vs' ηs' φ' k' hk' P' f'' C' nd' hget' hrK' hwK' hΩ'
    hrC' hwP' hP' P₁' P₂' ℓ α₀ α τ_p_0 τ_p w w' hPe hr hr' hsel G hle ht
  have hroot : root' = root := by
    rw [hget] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq] at hget'
    exact hget'.2.symm
  subst hroot
  have hout : out' = out := (Env.update_inj_m440B hget hΩ').symm
  subst hout
  by_contra hnt
  -- the true write and the crossing, at the root
  have hfk : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hrX : Read root' (Q ++ .field k :: P) C := hrK.append (Read.cons_iff.mpr ⟨_, hfk, hrC⟩)
  have hwX : Write root' (Q ++ .field k :: P) nd out' :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hk'' : k' < (vs'.set k' f'').length := by simpa using hk'
  have hfk' : (Value.adt T' n' false (some (αs', θ₀')) τs' vs' ηs' none φ').childAt (.field k') =
      some vs'[k'] := by simp [Value.childAt, hk']
  have hfk'' : (Value.adt T' n' false (some (αs', θ₀')) τs' (vs'.set k' f'') ηs' none
      φ').childAt (.field k') = some f'' := by
    simp only [Value.childAt]
    exact List.getElem?_set_self hk'
  have hrY : Read root' (Q' ++ .field k' :: P₁') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK'.append (Read.cons_iff.mpr ⟨_, hfk', hr⟩)
  have hrY' : Read out' (Q' ++ .field k' :: P₁') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') :=
    hwK'.readback.append (Read.cons_iff.mpr ⟨_, hfk'', hr'⟩)
  have hwY : Write root' (Q' ++ .field k' :: P') nd' out' :=
    Write.append hrK' (.fieldAdt rfl (List.getElem?_eq_getElem hk') rfl rfl hwP') hwK'
  have hYX' : (Q' ++ .field k' :: P₁') ++ .deref :: P₂' = Q' ++ .field k' :: P' := by
    rw [hPe]; simp
  by_cases h2 : (Q ++ .field k :: P) <+: (Q' ++ .field k' :: P₁')
  · -- below the written node: the decomposition's write turns the rewritten node into a node of
    -- its own head, not the new node
    obtain ⟨R₀, hR₀⟩ := h2
    rw [← hR₀, List.append_assoc] at hYX'
    rw [← hYX'] at hwY
    obtain ⟨v₁, v₁', hv₁, hw₁, hw₀⟩ := Write.split hwY
    cases Read.det hv₁ hrX
    have he : v₁' = nd := Read.det hw₀.readback hwX.readback
    cases R₀ with
    | nil => exact hhead _ _ _ _ hw₁ he
    | cons e R => exact hhead _ _ _ _ hw₁ he
  by_cases h1 : (Q' ++ .field k' :: P₁') <+: (Q ++ .field k :: P)
  · obtain ⟨R', hR'⟩ := h1
    cases R' with
    | nil => exact h2 ⟨[], by rw [← hR']; simp⟩
    | cons e R =>
        -- the written path crosses the borrow
        rw [← hR'] at hrX
        obtain ⟨v, hv, hvC⟩ := Read.split hrX
        cases Read.det hv hrY
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hvC
        obtain ⟨rfl, -⟩ := Value.childAt_mutBorrow_m440B hc
        have hpre₁ : (Q' ++ .field k' :: P₁') ++ [.deref] <+: Q ++ .field k :: P :=
          ⟨R, by rw [← hR']; simp⟩
        have hpre₂ : Q ++ [.field k] <+: Q ++ .field k :: P := ⟨P, by simp⟩
        rcases List.prefix_or_prefix_m440B hpre₁ hpre₂ with h | h
        · rcases List.prefix_concat_iff.mp h with h | h
          · have := (List.append_inj' h rfl).2
            simp at this
          · -- (ii) above `K`: the content changes only inside the folded `K`
            obtain ⟨R₀, hR₀⟩ := h
            rw [← hR₀] at hwK hrK
            obtain ⟨v₁, v₁', hv₁, hw₁, hw₀⟩ := Write.split hwK
            obtain ⟨v₂, hv₂, hK⟩ := Read.split hrK
            have hw : Read root' ((Q' ++ .field k' :: P₁') ++ [.deref]) w :=
              hrY.append (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩)
            cases Read.det hv₁ hw
            cases Read.det hv₂ hw
            have hw' : Read out' ((Q' ++ .field k' :: P₁') ++ [.deref]) w' :=
              hrY'.append (Read.cons_iff.mpr ⟨w', rfl, .base rfl rfl⟩)
            cases Read.det hw₀.readback hw'
            have hto := Write.toBC_congr hw₁ hK (Value.toBC_fold_content _ vs (vs.set k f'))
            apply hnt
            unfold HasType at ht ⊢
            rw [hto]
            exact ht
        · rcases List.prefix_concat_iff.mp h with h | h
          · have := (List.append_inj' h rfl).2
            simp at this
          · -- (iii) inside `K`'s field: the decomposition is anchored at `K`
            obtain ⟨P₁, hP₁⟩ := h
            simp only [List.append_assoc, List.singleton_append] at hP₁
            have hPP : P = P₁ ++ .deref :: R := by
              rw [← hP₁] at hR'
              simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
                List.cons.injEq, true_and] at hR'
              exact hR'.symm
            have hQQ : Q <+: Q' ++ .field k' :: P₁' := ⟨.field k :: P₁, hP₁⟩
            have hQeq : Q' = Q := by
              rcases List.prefix_or_prefix_m440B hQQ (List.prefix_append Q' (.field k' :: P₁'))
                with ⟨R₁, hR₁⟩ | ⟨R₁, hR₁⟩
              · cases R₁ with
                | nil => simpa using hR₁.symm
                | cons e₁ R₁ =>
                    -- `Q ⊊ Q'`: the fold at `Q'` is a folded value on the step's loan spine
                    exfalso
                    subst hR₁
                    simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
                      List.cons.injEq] at hP₁
                    obtain ⟨rfl, rfl⟩ := hP₁
                    obtain ⟨v, hv, hvK⟩ := Read.split hrK'
                    cases Read.det hv hrK
                    obtain ⟨c, hc, hcK⟩ := Read.cons_iff.mp hvK
                    rw [hfk] at hc
                    cases hc
                    rw [hPP, List.append_assoc, List.cons_append] at hP
                    exact Value.LoanSpineAlong.notFolded_prefix R₁ hP hcK _ _ _ _ _ _ _ _ _ rfl
              · cases R₁ with
                | nil => simpa using hR₁
                | cons e₁ R₁ =>
                    -- `Q' ⊊ Q`: `K` is a folded value on the decomposition's loan spine
                    exfalso
                    subst hR₁
                    simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
                      List.cons.injEq] at hP₁
                    obtain ⟨rfl, rfl⟩ := hP₁
                    obtain ⟨v, hv, hvK⟩ := Read.split hrK
                    cases Read.det hv hrK'
                    obtain ⟨c, hc, hcK⟩ := Read.cons_iff.mp hvK
                    rw [hfk'] at hc
                    cases hc
                    rw [hPe, List.append_assoc, List.cons_append] at hP'
                    exact Value.LoanSpineAlong.notFolded_prefix R₁ hP' hcK _ _ _ _ _ _ _ _ _ rfl
            -- (iii) the decomposition is the step's own
            subst hQeq
            simp only [List.append_cancel_left_eq, List.cons.injEq, PathElem.field.injEq] at hP₁
            obtain ⟨rfl, rfl⟩ := hP₁
            cases Read.det hrK' hrK
            obtain ⟨v, hv, hvY⟩ := Read.split hrY'
            cases Read.det hv hwK.readback
            obtain ⟨c, hc, hcY⟩ := Read.cons_iff.mp hvY
            have hfkf : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none
                φ).childAt (.field k) = some f' := by
              simp only [Value.childAt]
              exact List.getElem?_set_self hk
            rw [hfkf] at hc
            cases hc
            exact hnf ⟨P₁, R, ℓ, α₀, α, τ_p_0, τ_p, w, w', hPP, hr, hcY, hsel, G, hle, ht, hnt⟩
  · -- (i) off the written path: the borrow is unchanged
    have h₀ := (Write.read_disjoint_value hwX ⟨h2, h1⟩).mp hrY'
    cases Read.det h₀ hrY
    exact hnt ht


/-! ### VIS-DEAD at the step's own fold (round m440B, step 2 of the plan) -/

/-- **A trans-free typing of a mutable borrow by a mutable-borrow type is the congruence or
    Dead-Right only** (round m440B; the mutable-borrow case of `BC.SubtypeTF.structPath_inv`, with
    the congruence premises returned). -/
theorem BC.SubtypeTF.mutBorrow_cong_or_dr_m440B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {a : Option Lifetime} {x : Option BC.LftVar} {τ_p σ p c : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow a τ_p σ) (.mutBorrow x p c))
    (hwp : p.WellFormed D Δ) :
    ∃ b : Option Lifetime, x = b ∧
      ((BC.LftGe Γ a b ∧ BC.SubtypeTF D Δ Γ ∅ p τ_p ∧
          BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ a Α) σ c ∧ p.WellFormed D Δ) ∨
        BC.SubtypeTF.OnlyDeadRight D Δ Γ Α a b τ_p σ p c) := by
  cases h with
  | refl he =>
      simp only [BC.Ty.mutBorrow.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨a, rfl, .inl ⟨BC.LftLe.reflOld rfl, .refl rfl, .refl rfl, hwp⟩⟩
  | mutBorrow h0 h1 hge hp hc hwfp =>
      simp only [BC.Ty.mutBorrow.injEq] at h0 h1
      obtain ⟨e0, rfl, rfl⟩ := h0
      obtain ⟨e1, rfl, rfl⟩ := h1
      have e0' := congrArg BC.LftVar.toFree? e0
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e0'
      subst e0'
      exact ⟨_, e1, .inl ⟨hge, hp, hc, hwfp⟩⟩
  | @mutBorrowDeadRight _ _ _ _ β _ _ h1 hd _ _ _ =>
      simp only [BC.Ty.mutBorrow.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      by_cases hcg : BC.LftGe Γ a β ∧ BC.SubtypeTF D Δ Γ ∅ p τ_p ∧
          BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ a Α) σ c ∧ p.WellFormed D Δ
      · exact ⟨β, rfl, .inl hcg⟩
      · exact ⟨β, rfl, .inr ⟨hd, hcg⟩⟩
  | _ => simp only [reduceCtorEq] at *

/-- Structural paths compose (round m440B; copy of `Ty.StructAt.append_m15w3`, which is not
    upstream of this file). -/
theorem BC.Ty.StructAt.append_m440B {u v m : BC.Ty} {Q R : BC.PathElems}
    (h₁ : BC.Ty.StructAt u Q v) (h₂ : BC.Ty.StructAt v R m) : BC.Ty.StructAt u (Q ++ R) m := by
  induction h₁ with
  | nil => exact h₂
  | box _ ih => exact .box (ih h₂)
  | tuple hget _ ih => exact .tuple hget (ih h₂)
  | cons hget _ ih => exact .cons hget (ih h₂)
  | mutBorrow _ ih => exact .mutBorrow (ih h₂)

theorem m440B_foldl_acc {α : Lifetime} {acc : Finset Lifetime} {τs : List BC.Ty}
    (h : α ∈ acc) : α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
  induction τs generalizing acc with
  | nil => exact h
  | cons τ τs ih => exact ih (Finset.mem_union.mpr (Or.inl h))

theorem m440B_foldl_get {α : Lifetime} {acc : Finset Lifetime} {τs : List BC.Ty} (i : Nat)
    (hi : i < τs.length) (h : α ∈ τs[i].lifetimes) :
    α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
  induction τs generalizing acc i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero =>
          exact m440B_foldl_acc (τs := τs) (acc := acc ∪ τ.lifetimes)
            (Finset.mem_union.mpr (Or.inr h))
      | succ i => exact ih i (by simpa using hi) h

/-- A structural subterm names only lifetimes of the type it is read in (round m440B; copy of
    `m139A_structAt_lifetimes`, `Cleanup/PostWalkKit.lean`, downstream). -/
theorem BC.Ty.StructAt.lifetimes_m440B {τ u : BC.Ty} {R : BC.PathElems}
    (h : BC.Ty.StructAt τ R u) : u.lifetimes ⊆ τ.lifetimes := by
  induction h with
  | nil => exact fun _ hx => hx
  | box _ ih => exact fun x hx => by simpa [BC.Ty.lifetimes] using ih hx
  | tuple hget _ ih =>
      intro x hx
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [BC.Ty.lifetimes]
      exact m440B_foldl_get _ hi (he ▸ ih hx)
  | cons hget _ ih =>
      intro x hx
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [BC.Ty.lifetimes]
      exact m440B_foldl_get _ hi (he ▸ ih hx)
  | mutBorrow _ ih =>
      intro x hx
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr (ih hx)

/-- **VIS-DEAD at the step's own fold** (round m440B; m429I cp. 3 items 1 and 3, at the fold of
    the step): let a DEAD-RIGHT-F write the dead borrow whose BC type is the field type's own node
    (`hnode`) at the structural path `P` of the field `fv` (typed `fv ≤ F` at the empty index), and
    let the mutable borrow `Y` crossed at `P₁` (`P = P₁ ++ deref :: P₂`) lose the typing of its
    content at its promise (`hnt`). Then some mutable borrow crossed strictly above the written
    node is related to `F` only by Dead-Right (`BC.SubtypeTF.DeadRightAlong` along `P`), or `Y`'s
    node `&b mut (p | c)` in `F` is LIVE, with `b ≤ view(Y)`. Otherwise `Y` is typed by the
    congruence at a dead node, which is GOOD (`hgY`, DEAD-GOOD at `Y`'s node: `c ≤ p`); the old
    content's typing `w ≤ c` crosses no Dead-Right down to the written node, so it re-types the new
    content (`w' ≤ c`, the written node being the node itself), and `w' ≤ c ≤ p ≤ τ_p`. Round m491A:
    the premise is the dead clause at `Y`'s node only (was: `F` dead-good, which gives it), so the
    lemma also serves a non-endable root (P7, `reports/bc3-wA-m491.md`). -/
theorem Value.visDeadK_m440B {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {fv f' C : Value} {F : BC.Ty} {P P₁ P₂ : PathElems} {β : Option Lifetime}
    {τ'_p τ'_c : BC.Ty} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w w' : Value}
    (hfw : fv.toBC.WellFormed D Δ.toBC) (hFw : F.WellFormed D Δ.toBC)
    (hsub : BC.SubtypeTF D Δ.toBC Γh ∅ fv.toBC F)
    (hgY : ∀ (b : Option Lifetime) (p c : BC.Ty),
      BC.Ty.StructAt F (PathElems.toBCS P₁) (.mutBorrow (BC.LftVar.ofOpt b) p c) →
      BC.LftDead Γh b → BC.Subtype D Δ.toBC Γh ∅ c p)
    (hP : fv.StructAlong P)
    (hnode : BC.Ty.StructAt F (PathElems.toBCS P) (.mutBorrow β τ'_p τ'_c))
    (hrC : Read fv P C)
    (hwP : Write fv P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C)) f')
    (hPe : P = P₁ ++ .deref :: P₂)
    (hrY : Read fv P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hrY' : Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hnt : ¬ HasType D Δ Γh ∅ w' τ_p) :
    BC.SubtypeTF.DeadRightAlong D Δ.toBC Γh ∅ fv.toBC F (PathElems.toBCS P) ∨
    ∃ (b : Option Lifetime) (p c : BC.Ty),
      BC.Ty.StructAt F (PathElems.toBCS P₁) (.mutBorrow b p c) ∧ ¬ BC.LftDead Γh b ∧
      BC.LftGe Γh α b := by
  subst hPe
  obtain ⟨hP₁, hw₂⟩ := Value.StructAlong.split_fw hP hrY
  change w.StructAlong P₂ at hw₂
  obtain ⟨y, hy, hyC⟩ := Read.split hrC
  cases Read.det hy hrY
  obtain ⟨c₀, hc₀, hrw⟩ := Read.cons_iff.mp hyC
  simp only [Value.childAt, Option.some.injEq] at hc₀
  subst hc₀
  obtain ⟨w'', hww, hrY''⟩ := Write.crossed_content hwP hrY
  cases Read.det hrY'' hrY'
  have htoP : PathElems.toBCS (P₁ ++ .deref :: P₂) =
      PathElems.toBCS P₁ ++ .deref :: PathElems.toBCS P₂ := by
    rw [PathElems.toBCS_append_m409B]
    rfl
  rw [htoP] at hnode ⊢
  obtain ⟨m, hm, hmu⟩ := BC.Ty.StructAt.split_drr hnode
  have hσY : BC.Ty.StructAt fv.toBC (PathElems.toBCS P₁)
      (.mutBorrow α τ_p w.toBC) := by
    have h := Read.structAt_toBC hrY hP₁
    simp only [Value.toBC] at h
    exact h
  have hwY := hσY.wellFormed hfw
  obtain ⟨-, -, hwfw, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwY
  have hwm := hm.wellFormed hFw
  rcases BC.SubtypeTF.structPath_inv hσY hfw hsub with ⟨τu, hstu, hsubY, -⟩ |
      ⟨Q₁, e, Q₂, τ₁, hQe, hst₁, hnh⟩ | ⟨Q₁, Q₂, a₁, b₁, t₁, t₂, t₃, t₄, hQ, hσ₁, hτ₁, hdr⟩
  · cases hstu.det hm
    rw [BC.Ty.alphaS_empty] at hsubY
    cases hmu with
    | box _ => cases hsubY with | _ => simp only [reduceCtorEq] at *
    | @mutBorrow x p c _ _ hcu =>
        obtain ⟨-, hwp, -, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwm
        obtain ⟨b, rfl, ⟨hge, hp, hc, -⟩ | hodr⟩ :=
          BC.SubtypeTF.mutBorrow_cong_or_dr_m440B hsubY hwp
        · rw [BC.LftSet.filterLe_empty] at hc
          by_cases hb : BC.LftDead Γh b
          · -- a dead node: DEAD-GOOD, and the new content re-typed below it
            have hgood : BC.Subtype D Δ.toBC Γh ∅ c p := by
              refine hgY b p c ?_ hb
              rw [← BC.LftVar.monadLift_eq_ofOpt]
              exact hm
            have hσw : BC.Ty.StructAt w.toBC (PathElems.toBCS P₂) C.toBC :=
              Read.structAt_toBC hrw hw₂
            rcases BC.SubtypeTF.structPath_inv hσw hwfw hc with ⟨τc, hstc, -, hrebC⟩ |
                ⟨Z₁, e', Z₂, τ₂, hZe, hst₂, hnh₂⟩ |
                ⟨Z₁, Z₂, a₂, b₂, s₁, s₂, s₃, s₄, hZ, hσ₂, hτ₂, hdr₂⟩
            · cases hstc.det hcu
              have hrep := Write.toBC_replaceAt_struct P₂ hw₂ hrw hww
              have h' := hrebC _ _ hrep (by
                rw [BC.Ty.alphaS_empty]
                exact .refl (by simp [Value.toBC]))
              exact absurd (BC.Subtype.trans (BC.Subtype.trans h'.toSubtype hgood)
                hp.toSubtype) hnt
            · rw [hZe] at hcu
              exact absurd (hcu.prefix_structHead hst₂) hnh₂
            · left
              refine ⟨PathElems.toBCS P₁ ++ .deref :: Z₁, Z₂, a₂, b₂, s₁, s₂, s₃, s₄,
                by rw [hZ]; simp, BC.Ty.StructAt.append_m440B hσY (.mutBorrow hσ₂),
                BC.Ty.StructAt.append_m440B hm (.mutBorrow hτ₂), ?_⟩
              rw [BC.Ty.alphaS_empty]
              rw [BC.Ty.alphaS_empty] at hdr₂
              exact hdr₂
          · exact .inr ⟨b, p, c, hm, hb, hge⟩
        · left
          refine ⟨PathElems.toBCS P₁, PathElems.toBCS P₂, α, b, τ_p, w.toBC, p, c, rfl, hσY, hm,
            ?_⟩
          rw [BC.Ty.alphaS_empty]
          exact hodr
  · rw [hQe] at hm
    have hm' : BC.Ty.StructAt F (Q₁ ++ e :: (Q₂ ++ .deref :: PathElems.toBCS P₂))
        (.mutBorrow β τ'_p τ'_c) := by
      rw [hQe] at hnode
      simpa using hnode
    exact absurd (hm'.prefix_structHead hst₁) hnh
  · left
    refine ⟨Q₁, Q₂ ++ .deref :: PathElems.toBCS P₂, a₁, b₁, t₁, t₂, t₃, t₄, by rw [hQ]; simp,
      hσ₁, hτ₁, hdr⟩

/-- **R-LIVE is a bad header naming a hidden lifetime of the crossed borrow's chain** (round m440B;
    m429I cp. 3 item 1, VIS-DEAD's lifetime half): if a crossed borrow `Y` of the field `k` of the
    fold `K` at `⟨i, Q⟩` (current frame) is selected by the walk gate and its node in `K`'s field
    type is a live `&b mut (p | c)` below `Y`'s view, then `b` is a hidden lifetime of
    `{α₀} ∪ chain(α₀)` named by `K`'s HEADER (not one of `K`'s existentials: G-IFHC). In particular
    `K`'s header is not BC-visible (`hidden_wf`): `K` lies inside another fold or an activated node
    (crate KBH). The `∅`-viewed disjunct of the gate has no live node below its view. -/
theorem Env.outDRLive_m440B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω : Env} {ad : Bool} (hhw : Env.HiddenWf Γ Ω) (hwf : Env.WellFormed D Δ Γ Ω ad) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    (hb : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hcur : i < Ω.curFrame.bindings.length) {P₁ : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrY : Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hsel : Env.WalkGate D Γ Tr Ω i root Q α₀ α ∨ Env.DrMemberSel_m294A Γ Ω i α₀ α)
    {T_d : BC.TypeDecl} (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {b : Option Lifetime} {p c : BC.Ty}
    (hst : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁)
      (.mutBorrow b p c))
    (hlive : ¬ BC.LftDead (Env.hctx Γ Ω) b) (hge : BC.LftGe (Env.hctx Γ Ω) α b) :
    ∃ b', b = some b' ∧ b' ∈ Ω.hidden ∧ b' ∉ ηs ∧
      b' ∈ (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes ∧
      ((b' = α₀ ∨ b' ∈ Env.chain Ω α₀) ∨ ∃ a, α = some a ∧ (b' = a ∨ b' ∈ Env.chain Ω a)) := by
  cases b with
  | none => exact absurd (.emptyDead rfl) hlive
  | some b' =>
      have hl' : b' ∈ (Env.hctx Γ Ω).live := by
        by_contra h
        exact hlive (.dead rfl h)
      have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
      have hEY : EnvRead Ω ⟨i, Q ++ .field k :: P₁⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
        .base hl (hrK.append (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hrY⟩))
      have hle : BC.LftLe (Env.hctx Γ Ω) (some b') (some α₀) :=
        BC.LftLe.trans hge (hwf.view_le_init hEY)
      have hoff : ∀ d, Ω.curFrame.bindings.length ≤ Call.Env.outOffset (d + 1) Ω := fun d => by
        simp only [Call.Env.outOffset]
        omega
      rcases hsel with
        (⟨hge₂, -⟩ | ⟨d, hd, -⟩ | ⟨hs, hnh⟩ | ⟨hge₂, -⟩ | ⟨rfl, -⟩ | ⟨a, rfl, ha, hnh⟩) | ⟨hge₂, -⟩
      · exact absurd hge₂ (by omega)
      · exact absurd (le_trans (hoff d) hd) (by omega)
      · rcases hs with hα | ⟨ho, -⟩
        · obtain ⟨hαh, hαp⟩ := Finset.mem_sdiff.mp hα
          obtain ⟨a, ha, hah, -⟩ := Env.lftLe_unprot_m99B hhw.not_live hle rfl
            (List.mem_toFinset.mp hαh) hαp hlive
          obtain rfl := Option.some.inj ha
          have hchain := Env.hctx_lftLe_hidden_chain hhw.2.1 hle hah (List.mem_toFinset.mp hαh) hαp
          have hnη : b' ∉ ηs := fun hη => hnh ⟨⟨i, Q⟩, .field 0, [], T, n, some (αs, θ₀), τs, vs, ηs,
            none, φ, rfl, rfl, .base hl hrK, by
              rcases hchain with rfl | hc
              · exact .inl hη
              · exact .inr ⟨b', hη, hc⟩⟩
          have hmemF : b' ∈ ((T_d.fieldTypesExists n αs τs (ηs.map some))[k]).lifetimes :=
            BC.Ty.StructAt.lifetimes_m440B hst (by
              simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
          rcases ABS.mem_fieldTypes_lifetimes (T := T) (List.getElem?_eq_getElem hk') hmemF with h | h
          · exact ⟨b', rfl, hah, hnη, h, .inl hchain⟩
          · exact absurd (by simpa using h) hnη
        · exact absurd ho (by simp only [Env.OutsideCurFrame]; omega)
      · exact absurd hge₂ (by omega)
      · exact (BC.LftLe.not_le_none hl' hge).elim
      · obtain ⟨hah, hap⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨c', hc', hc'h, -⟩ := Env.lftLe_unprot_m99B hhw.not_live hge rfl
          (List.mem_toFinset.mp hah) hap hlive
        obtain rfl := Option.some.inj hc'
        have hchain := Env.hctx_lftLe_hidden_chain hhw.2.1 hge hc'h (List.mem_toFinset.mp hah) hap
        have hnη : b' ∉ ηs := fun hη => hnh ⟨⟨i, Q⟩, .field 0, [], T, n, some (αs, θ₀), τs, vs, ηs,
          none, φ, rfl, rfl, .base hl hrK, by
            rcases hchain with rfl | hc
            · exact .inl hη
            · exact .inr ⟨b', hη, hc⟩⟩
        have hmemF : b' ∈ ((T_d.fieldTypesExists n αs τs (ηs.map some))[k]).lifetimes :=
          BC.Ty.StructAt.lifetimes_m440B hst (by
            simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
        rcases ABS.mem_fieldTypes_lifetimes (T := T) (List.getElem?_eq_getElem hk') hmemF with h | h
        · exact ⟨b', rfl, hc'h, hnη, h, .inr ⟨a, rfl, hchain⟩⟩
        · exact absurd (by simpa using h) hnη
      · exact absurd hge₂ (by omega)

/-! ### The outer-level DEAD-RIGHT-F and the residue of row `deadRightUngated` (round m440B) -/

/-- Proof-only (round m440B): **a DEAD-RIGHT-F at the outer level of its field's typing**:
    `Env.FoldDeadRightAt` with its data, its path `P` structural and shorter than `m`, and the dead
    borrow's BC type the field type's own node at `P` (for every declaration of the fold's type).
    The steps built by `Env.FoldDeadRightAt.of_deadRightAlongP_m17w3` are of this kind
    (`Env.FoldDeadRightAt.of_deadRightAlongN_m440B`). Round m471B: located — the written path
    `Q ++ field k :: P` is a prefix of `L₀` (the bound the walk dispatch proves safe). -/
def Env.FoldDeadRightOuter_m440B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) (m : Nat) (L₀ : PathElems) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems) (f' : Value)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    Ω.bindings[i]? = some (.named x, root) ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Write vs[k] P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
      f' ∧
    (∀ P' S y, P = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅) ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))) ∧
    (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed
      D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).AllValidLifetimes (Env.hctx Γ Ω) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update i out ∧ P.length < m ∧ vs[k].StructAlong P ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.mutBorrow β τ'_p τ'_c)) ∧
    ∃ Y, L₀ = Q ++ .field k :: P ++ Y

/-- The outer-level step is a DEAD-RIGHT-F step. -/
theorem Env.FoldDeadRightOuter_m440B.toAt {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} {m : Nat} {L₀ : PathElems} (h : Env.FoldDeadRightOuter_m440B D Δ Γ i Ω Ω' m L₀) :
    Env.FoldDeadRightAt D Δ Γ i Ω Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, hhard, hleaf, hxwf, hxal, hre, hΩ, -⟩ := h
  exact ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, hhard, hleaf, hxwf, hxal, hre, hΩ⟩

/-- Proof-only (round m440B): **the residue of row `deadRightUngated`** at the DEAD-RIGHT-F
    `Ω₁ ⟶ Ω₂` of the binding `i` (written at the loan spine `P` of the field `k` of the fold at `Q`
    of the binding `x`, the dead borrow of BC type `&β mut (τ'_p | τ'_c)`): either
    * (R-NS) the step is not at the outer level of its field's typing (its path is not structural,
      or the dead borrow's type is not the field type's node there: a tied level below
      Subtype-Cons-Adt, a forgetting stop above, ESC-WRAP), or
    * (R-IDX) the fold's field is typed at a non-empty index (visible shared loans above it,
      m390I's (d), DRCROSS-SURG), or
    * (R-CR) the binding is not an endable entry root of the End (the call-return End's `NoHard`
      roots: no DEAD-GOOD there, m405I F4), or
    * (R-LIVE) a selected crossed borrow `Y` of the step's own field loses the typing of its content
      at its promise in `Γ^Ω`, and `Y`'s node in the field type is a LIVE mutable-borrow type
      `&b mut (p | c)` with `b ≤ view(Y)`: a bad header at a live node (crate KBH,
      `reports/bc3-wI-m429.md` cp. 2; the step owed there is RAISE-DR one fold out); `b` is then a
      hidden lifetime of `{α₀} ∪ chain(α₀)` named by the fold's HEADER, not by its existentials
      (`Env.outDRLive_m440B`), so the fold's header is not BC-visible. -/
def Env.OutDRRes_m440B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Alpha : Finset Lifetime) (Ω₀ Ω₁ : Env) (i : Nat)
    (Ω₂ : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (_ : k < vs.length) (P : PathElems) (f' C : Value)
    (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    Ω₁.bindings[i]? = some (.named x, root) ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
    Ω₂ = Ω₁.update i out ∧ Read vs[k] P C ∧
    Write vs[k] P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C)) f' ∧
    (¬ (vs[k].StructAlong P ∧ ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
            (.mutBorrow β τ'_p τ'_c)) ∨
      Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q ≠ ∅ ∨
      ¬ Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x ∨
      ∃ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w w' : Value) (T_d : BC.TypeDecl) (_ : D.HasTypeDecl T T_d)
        (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
        (b : Option Lifetime) (p c : BC.Ty),
        P = P₁ ++ .deref :: P₂ ∧ Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
        (Env.WalkGate D (Γ.endLifetimes Alpha) Tr Ω₁ i root Q α₀ α ∨
          Env.DrMemberSel_m294A (Γ.endLifetimes Alpha) Ω₁ i α₀ α) ∧
        ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ w' τ_p ∧
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁)
          (.mutBorrow b p c) ∧
        ¬ BC.LftDead (Env.hctx (Γ.endLifetimes Alpha) Ω₁) b ∧
        BC.LftGe (Env.hctx (Γ.endLifetimes Alpha) Ω₁) α b ∧
        ∃ b', b = some b' ∧ b' ∈ Ω₁.hidden ∧ b' ∉ ηs ∧
          b' ∈ (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes ∧
          (b' = α₀ ∨ b' ∈ Env.chain Ω₁ α₀))

end BorrowCheck.LLBCA

end
