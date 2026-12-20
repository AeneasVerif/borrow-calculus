module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesWrapEC

@[expose] public section

/-! # The REAL measure with a third component for the wraps (round m72D, W2)

`reports/bc3-wD-m72.md`. Round m70D's measure `Env.realLt_m70D μ₂` (`openMbCount`, then `μ₂`)
is lowered by DEAD-RIGHT-F (`openMbCount`) and D-RES (`rlTrueCount`), but not by the two wraps
that keep both counts: WRAP-V-F₀ of a node holding no counted mutable borrow (row `wrapv₀` of
`Env.DropRow_m71D`) and ARL-WRAP (row `arl`); both rows carried the measure as a hypothesis.

The third component `Env.openNodes_m72D` counts the nodes that are not strictly below a
**wrapper** (a virtual mutable loan or an activated reserved loan; a wrapper counts `0`). A wrap
of a node `N` that is not a wrapper, at a path crossing no wrapper (`Env.WrapSiteOpen_m72D`),
lowers it by `openNodes N ≥ 1`, keeps `rlTrueCount` and does not raise `openMbCount`.

A side condition is unavoidable: both step relations accept a wrapper as the wrapped node (and a
path below a wrapper), where no `Nat` measure can go down forever. It holds wherever a wrap is
needed: an unlanded subject strictly below the wrapped node has no virtual mutable loan (folded
spine) and no activated reserved loan (`Value.InArlArbContent`) on its path
(`Value.wrapSiteOpen_of_unlanded_m72D`).

Here (additive, with no open obligation; nothing is used by the build): the count and its write lemma, the
lexicographic measure `Env.realLt3_m72D` (`openMbCount`, `rlTrueCount`, `openNodes`) with its
well-foundedness, the located ARL-WRAP `Env.FoldArlWrapAt_m72D`, the measure lemmas
`Env.FoldWrapVAtEC_m72D.realLt3_m72D` / `Env.FoldArlWrapAt_m72D.realLt3_m72D`, the rows
`Env.DropRow_m72D` (every row lowers `Env.realLt3_m72D`, with no measure hypothesis),
`Env.DropRow_m72D.step`, `Env.DropSelect_m72D`, `Env.realCover_of_dropSelect_m72D` and
`Env.hiddenPhase_of_dropSelect_m72D`.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The count -/

/-- Proof-only (round m72D): a **wrapper** node (a virtual mutable loan or an activated reserved
    loan): what lies strictly below it is landed (`Value.LandedAt`'s first and third disjuncts). -/
def Value.IsWrap_m72D : Value → Prop
  | .virtualMutLoan .. | .activatedResLoan .. => True
  | _ => False

mutual
/-- Proof-only (round m72D): **the nodes of a value not strictly below a wrapper**; a wrapper
    counts `0`, every other node `1` plus its children. -/
def Value.openNodes_m72D : Value → Nat
  | .virtualMutLoan .. | .activatedResLoan .. => 0
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .mutBorrow _ _ _ _ _ v | .ifThenElse _ _ v _ _ | .var _ v
  | .pinnedMutBorrow _ _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v | .fakeMutLoan _ v
  | .shrLoan _ _ _ v | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .bot (some v) _ | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) =>
      v.openNodes_m72D + 1
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => Values.openNodes_m72D vs + 1
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .bot none _
  | .fnPtr .. => 1

/-- The count of a list of values. -/
def Values.openNodes_m72D : List Value → Nat
  | [] => 0
  | v :: vs => v.openNodes_m72D + Values.openNodes_m72D vs
end

theorem Values.openNodes_set_m72D :
    ∀ {vs : List Value} {i : Nat} {x y : Value}, vs[i]? = some y →
      Values.openNodes_m72D (vs.set i x) + y.openNodes_m72D =
        Values.openNodes_m72D vs + x.openNodes_m72D
  | [], _, _, _, h => by simp at h
  | v :: vs, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.openNodes_m72D]
      omega
  | v :: vs, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := Values.openNodes_set_m72D (x := x) h
      simp only [List.set_cons_succ, Values.openNodes_m72D]
      omega

/-- A node that is not a wrapper counts at least `1`. -/
theorem Value.openNodes_pos_m72D {v : Value} (h : ¬ v.IsWrap_m72D) : 0 < v.openNodes_m72D := by
  cases v with
  | virtualMutLoan | activatedResLoan => exact absurd trivial h
  | lit | var | tuple | variants | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | resLoan | cyclicResLoan | box | adt | fnPtr | ifThenElse =>
      simp [Value.openNodes_m72D]
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.openNodes_m72D]
      | some w => simp [Value.openNodes_m72D]
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.openNodes_m72D]
      | some w => simp [Value.openNodes_m72D]
  | bot o _ =>
      cases o with
      | none => simp [Value.openNodes_m72D]
      | some w => simp [Value.openNodes_m72D]

/-- Proof-only (round m72D): **`P` crosses no wrapper of `v`**: no node read at a strict prefix
    of `P` is a virtual mutable loan or an activated reserved loan. -/
def Value.NoWrapAlong_m72D (v : Value) (P : PathElems) : Prop :=
  ∀ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (x : Value), P = P₁ ++ e :: P₂ →
    Read v P₁ x → ¬ x.IsWrap_m72D

theorem Value.NoWrapAlong_m72D.tail {v c : Value} {e : PathElem} {P : PathElems}
    (h : v.NoWrapAlong_m72D (e :: P)) (hc : v.childAt e = some c) : c.NoWrapAlong_m72D P := by
  intro P₁ e' P₂ x hP hr
  exact h (e :: P₁) e' P₂ x (by rw [hP]; rfl) (Read.cons_iff.mpr ⟨c, hc, hr⟩)

theorem Value.NoWrapAlong_m72D.head {v : Value} {e : PathElem} {P : PathElems}
    (h : v.NoWrapAlong_m72D (e :: P)) : ¬ v.IsWrap_m72D :=
  h [] e P v rfl (.base rfl rfl)

/-- No wrapper crossed, in particular no virtual mutable loan. -/
theorem Value.NoWrapAlong_m72D.noVml {v : Value} {P : PathElems} (h : v.NoWrapAlong_m72D P) :
    v.NoVmlAlong P := by
  intro P₁ e P₂ x hP hr a b c τ l hx
  subst hx
  exact h P₁ e P₂ _ hP hr trivial

/-- The prefix of a path crossing no wrapper crosses none. -/
theorem Value.NoWrapAlong_m72D.prefix {v : Value} {P R : PathElems}
    (h : v.NoWrapAlong_m72D (P ++ R)) : v.NoWrapAlong_m72D P := by
  intro P₁ e P₂ x hP hr
  exact h P₁ e (P₂ ++ R) x (by rw [hP]; simp) hr

/-- **A write at a path crossing no wrapper replaces the count of the old node by the new one's.** -/
theorem Write.openNodes_add_m72D {w w' nv : Value} {P : PathElems} (hw : Write w P nv w') :
    ∀ {old : Value}, Read w P old → w.NoWrapAlong_m72D P →
      w'.openNodes_m72D + old.openNodes_m72D = w.openNodes_m72D + nv.openNodes_m72D := by
  induction hw with
  | base hP hout =>
      intro old hr _
      subst hP hout
      cases Read.det hr (.base rfl rfl)
      omega
  | virtualMutLoan hv hP _ _ _ =>
      intro _ _ hnw
      subst hv hP
      exact (hnw.head trivial).elim
  | activatedResLoan hv hP _ _ _ =>
      intro _ _ hnw
      subst hv hP
      exact (hnw.head trivial).elim
  | var hv hP hout _ ih | derefBox hv hP hout _ ih | derefMutBorrow hv hP hout _ ih
  | cyclicMutBorrow hv hP hout _ ih | pinnedMutBorrow hv hP hout _ ih
  | fakeMutLoan hv hP hout _ ih | shrLoan hv hP hout _ ih | activatedResBorrow hv hP hout _ ih
  | resLoan hv hP hout _ ih | cyclicResLoan hv hP hout _ ih | ifThenElse hv hP hout _ ih
  | bot hv hP hout _ ih | deadMutBorrow hv hP hout _ ih | deadShrBorrow hv hP hout _ ih =>
      intro old hr hnw
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have ht := hnw.tail hc
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc ht
      simp only [Value.openNodes_m72D]
      omega
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      intro old hr hnw
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have ht := hnw.tail hc
      simp only [Value.childAt] at hc
      rw [hi] at hc
      cases hc
      have := ih hrc ht
      have hs := Values.openNodes_set_m72D (x := v_i') hi
      simp only [Value.openNodes_m72D]
      omega
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout _ ih =>
      intro old hr hnw
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have ht := hnw.tail hc
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc ht
      have hs := Values.openNodes_set_m72D (x := υ') hf
      simp only [Value.openNodes_m72D]
      omega
  | @fieldVariants v₀ v_n out₀ υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      intro old hr hnw
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have ht := hnw.tail hc
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc ht
      have hs := Values.openNodes_set_m72D (x := υ') hf
      simp only [Value.openNodes_m72D]
      omega

/-- Proof-only (round m72D): the count of an environment. -/
def Env.openNodes_m72D (Ω : Env) : Nat :=
  (Ω.bindings.map fun q => q.2.openNodes_m72D).sum

private theorem sum_map_set_m72D {f : BC.Binder × Value → Nat} :
    ∀ {l : List (BC.Binder × Value)} {i : Nat} {x y : BC.Binder × Value}, l[i]? = some y →
      ((l.set i x).map f).sum + f y = (l.map f).sum + f x
  | [], _, _, _, h => by simp at h
  | a :: l, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
  | a :: l, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := sum_map_set_m72D (f := f) (x := x) h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

theorem Env.openNodes_update_m72D {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    (hget : Ω.bindings[i]? = some (b, root)) :
    Env.openNodes_m72D (Ω.update i out) + root.openNodes_m72D =
      Env.openNodes_m72D Ω + out.openNodes_m72D := by
  unfold Env.openNodes_m72D
  rw [Env.bindings_update Ω i out hget]
  exact sum_map_set_m72D (f := fun q : BC.Binder × Value => q.2.openNodes_m72D) hget

/-! ## The lexicographic measure -/

/-- Proof-only (round m72D): **the REAL measure**: `openMbCount`, then `rlTrueCount`, then
    `openNodes_m72D`, lexicographically. -/
def Env.realLt3_m72D (Ω' Ω : Env) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
    (Ω'.openMbCount, Ω'.rlTrueCount, Env.openNodes_m72D Ω')
    (Ω.openMbCount, Ω.rlTrueCount, Env.openNodes_m72D Ω)

/-- The measure is well founded. -/
theorem Env.realLt3_m72D.wf : WellFounded Env.realLt3_m72D := by
  have hw : WellFounded (fun (p q : Nat × Nat × Nat) =>
      Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) p q) :=
    (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf
  exact InvImage.wf (fun Ω => (Ω.openMbCount, Ω.rlTrueCount, Env.openNodes_m72D Ω)) hw

theorem Env.realLt3_m72D.iff {Ω' Ω : Env} :
    Env.realLt3_m72D Ω' Ω ↔ Ω'.openMbCount < Ω.openMbCount ∨
      (Ω'.openMbCount = Ω.openMbCount ∧ (Ω'.rlTrueCount < Ω.rlTrueCount ∨
        (Ω'.rlTrueCount = Ω.rlTrueCount ∧ Env.openNodes_m72D Ω' < Env.openNodes_m72D Ω))) := by
  simp only [Env.realLt3_m72D, Prod.lex_def]

/-- Round m70D's measure at `μ₂ = rlTrueCount` is finer. -/
theorem Env.realLt_m70D.toLt3_m72D {Ω' Ω : Env} (h : Env.realLt_m70D Env.rlTrueCount Ω' Ω) :
    Env.realLt3_m72D Ω' Ω := by
  rw [Env.realLt3_m72D.iff]
  rcases h with h | ⟨he, h⟩
  · exact .inl h
  · exact .inr ⟨he, .inl h⟩

/-- `openMbCount` going down lowers the measure. -/
theorem Env.realLt3_m72D.of_openMb {Ω' Ω : Env} (h : Ω'.openMbCount < Ω.openMbCount) :
    Env.realLt3_m72D Ω' Ω :=
  Env.realLt3_m72D.iff.mpr (.inl h)

/-! ## A wrap at an open site lowers the measure -/

/-- Proof-only (round m72D): **an open wrap site**: in the binding `i`, the path `π` crosses no
    wrapper and its node is not a wrapper. -/
def Env.WrapSiteOpen_m72D (Ω : Env) (i : Nat) (π : PathElems) : Prop :=
  ∃ (x : String) (root : Value), Ω.bindings[i]? = some (.named x, root) ∧
    root.NoWrapAlong_m72D π ∧ ∀ N, Read root π N → ¬ N.IsWrap_m72D

/-- **The site is open below an unlanded subject**: if the subject at `π ++ e :: R` of a binding
    is not landed, then no wrapper lies on `π ++ [e]` (a virtual mutable loan stops the folded
    spine, an activated reserved loan puts the rest in its content). -/
theorem Value.wrapSiteOpen_of_unlanded_m72D {Ω : Env} {root : Value} {π R : PathElems}
    {e : PathElem} {a : Lifetime} (h : ¬ root.LandedAt D Ω (π ++ e :: R) a) :
    root.NoWrapAlong_m72D (π ++ e :: R) := by
  intro P₁ e₁ P₂ x hP hr hx
  have hsp : root.FoldedSpineAlong (π ++ e :: R) := by
    by_contra hn
    exact h (.inl hn)
  rw [hP] at hsp
  have hs := Value.FoldedSpineAlong.suffix_m68D hsp hr
  cases x with
  | virtualMutLoan =>
      cases e₁ with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at hs
  | activatedResLoan α τ_p τ_c β τ_f c =>
      cases e₁ with
      | loan =>
          exact h (.inr (.inr (.inl ⟨P₁, P₂, _, hP, hr, .inr ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩⟩)))
      | var | deref | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at hs
  | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr
  | ifThenElse => exact hx

/-- **An open site from an unlanded subject strictly below the node.** -/
theorem Env.wrapSiteOpen_of_unlanded_m72D {Ω : Env} {i : Nat} {x : String} {root : Value}
    {π R : PathElems} {e : PathElem} {a : Lifetime}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (h : ¬ root.LandedAt D Ω (π ++ e :: R) a) : Env.WrapSiteOpen_m72D Ω i π := by
  have hnw := Value.wrapSiteOpen_of_unlanded_m72D h
  exact ⟨x, root, hget, (by
    have h' : root.NoWrapAlong_m72D (π ++ (e :: R)) := hnw
    exact Value.NoWrapAlong_m72D.prefix h'), fun N hr => hnw π e R N rfl hr⟩

/-- **A wrap at an open site lowers the measure** (the generic computation): replacing the node
    `N` of the binding `i` at `π` by `u` with `openMbCount u ≤ openMbCount N`,
    `rlTrueCount u = rlTrueCount N` and `openNodes u < openNodes N`. -/
theorem Env.realLt3_update_m72D {Ω : Env} {i : Nat} {b : BC.Binder} {root out N u : Value}
    {π : PathElems} (hget : Ω.bindings[i]? = some (b, root)) (hr : Read root π N)
    (hw : Write root π u out) (hb : PathElem.bot ∉ π) (hnw : root.NoWrapAlong_m72D π)
    (hmb : u.openMbCount ≤ N.openMbCount) (hrl : u.rlTrueCount = N.rlTrueCount)
    (hon : u.openNodes_m72D < N.openNodes_m72D) :
    Env.realLt3_m72D (Ω.update i out) Ω := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have h1 := hw.openMbCount_add hr hb hnw.noVml
  have h2 : (Ω.update i out).rlTrueCount + N.rlTrueCount = Ω.rlTrueCount + u.rlTrueCount :=
    EnvWrite.rlTrueCount_add (π := ⟨i, π⟩) (.base hl hr) (.base hl hw rfl)
  have h3 := hw.openNodes_add_m72D hr hnw
  have h4 := Env.openNodes_update_m72D (out := out) hget
  rw [Env.realLt3_m72D.iff]
  by_cases hlt : u.openMbCount < N.openMbCount
  · exact .inl (Env.openMbCount_update_lt hget (by omega))
  · exact .inr ⟨Env.openMbCount_update_eq hget (by omega), .inr ⟨by omega, by omega⟩⟩

/-- **WRAP-V-F (EC) at an open site lowers the measure** (W2: the row `wrapv₀` needs no measure
    hypothesis). -/
theorem Env.FoldWrapVAtEC_m72D.realLt3_m72D {Mb : Value → Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {π : PathElems} (h : Env.FoldWrapVAtEC_m72D Mb D Δ Γ Ω Ω' i π)
    (hop : Env.WrapSiteOpen_m72D Ω i π) : Env.realLt3_m72D Ω' Ω := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, rfl, -,
    hget, hQ, hrK, hwK, -, hP, hrN, hwP, -, -, -, -, -, -, -, -, rfl⟩ := h
  obtain ⟨x', root', hget', hnw, hN⟩ := hop
  rw [hget] at hget'
  cases hget'
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N τ_N []) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  exact Env.realLt3_update_m72D hget hrAll hwAll hbot hnw (by simp [Value.openMbCount])
    (by simp [Value.rlTrueCount])
    (by simpa [Value.openNodes_m72D] using Value.openNodes_pos_m72D (hN N hrAll))

/-! ## ARL-WRAP, located -/

/-- Proof-only (round m72D): **ARL-WRAP, located** at the binding `i` and the path
    `π = Q ++ .field k :: P` of the wrapped node (the conjuncts of `Env.FoldFieldRewrite` with
    `u = ARL(α', τ_p', τ_c', β', X, N)`; round m269A's `act_realized` clauses dropped, round
    m335A). -/
def Env.FoldArlWrapAt_m72D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env)
    (i : Nat) (π : PathElems) : Prop :=
  ∃ (N : Value) (α' : Option Lifetime) (τ_p' τ_c' : BC.Ty) (β' : Option Lifetime) (X : BC.Ty)
    (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems) (f' : Value),
    π = Q ++ .field k :: P ∧
    i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P N ∧
    Write vs[k] P (.activatedResLoan α' τ_p' τ_c' β' X N) f' ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ N
      (.activatedResLoan α' τ_p' τ_c' β' X N)) ∧
    (Value.activatedResLoan α' τ_p' τ_c' β' X N).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (Value.activatedResLoan α' τ_p' τ_c' β' X N).AllValidLifetimes (Env.hctx Γ Ω) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update i out

/-- A located ARL-WRAP is an ARL-WRAP step. -/
theorem Env.FoldArlWrapAt_m72D.toStep {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {i : Nat}
    {π : PathElems} (h : Env.FoldArlWrapAt_m72D D Δ Γ Ω Ω' i π) : Env.FoldArlWrapStep D Δ Γ Ω Ω' := by
  obtain ⟨N, α', τ_p', τ_c', β', X, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -,
    h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩ := h
  exact ⟨N, α', τ_p', τ_c', β', X, ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f',
    h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩⟩

/-- An ARL-WRAP step is located somewhere. -/
theorem Env.FoldArlWrapStep.located_m72D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FoldArlWrapStep D Δ Γ Ω Ω') : ∃ i π, Env.FoldArlWrapAt_m72D D Δ Γ Ω Ω' i π := by
  obtain ⟨N, α', τ_p', τ_c', β', X, ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f',
    h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩⟩ := h
  exact ⟨i, Q ++ .field k :: P, N, α', τ_p', τ_c', β', X, x, root, out, Q, T, n, αs, θ₀, τs, vs,
    ηs, φ, k, hk, P, f', rfl, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩

/-- **ARL-WRAP at an open site lowers the measure** (settles ARL-WRAP's measure, open since round
    m68D): it keeps `openMbCount` and `rlTrueCount` (the wrapper passes both through) and lowers
    `openNodes_m72D`. -/
theorem Env.FoldArlWrapAt_m72D.realLt3_m72D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {i : Nat} {π : PathElems} (h : Env.FoldArlWrapAt_m72D D Δ Γ Ω Ω' i π)
    (hop : Env.WrapSiteOpen_m72D Ω i π) : Env.realLt3_m72D Ω' Ω := by
  obtain ⟨N, α', τ_p', τ_c', β', X, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f',
    rfl, -, hget, hQ, hrK, hwK, hP, hrN, hwP, -, -, -, -, rfl⟩ := h
  obtain ⟨x', root', hget', hnw, hN⟩ := hop
  rw [hget] at hget'
  cases hget'
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.activatedResLoan α' τ_p' τ_c' β' X N) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  exact Env.realLt3_update_m72D hget hrAll hwAll hbot hnw (by simp [Value.openMbCount])
    (by simp [Value.rlTrueCount])
    (by simpa [Value.openNodes_m72D] using Value.openNodes_pos_m72D (hN N hrAll))

/-! ## The rows, with the measure proved for every row -/

/-- Proof-only (round m72D): **the realization rows at the binding `i`, every one lowering
    `Env.realLt3_m72D` with no measure hypothesis**:
    * round m70D's rows at `μ₂ = rlTrueCount` (`dr`, `drs`, `ta` lower `openMbCount`; `dres`
      lowers `rlTrueCount`, `Env.FoldResFlipStep.realLt_m70D`; m70's `arl` alternative carries
      its own measure and is subsumed by `arlOpen` below);
    * `wrapv`: the EC wrap of a node holding a counted mutable borrow (lowers `openMbCount`);
    * `wrapvOpen`: the EC wrap at an open site (any node; lowers `openNodes_m72D`);
    * `arlOpen`: ARL-WRAP at an open site (lowers `openNodes_m72D`).
    Round m493B: each step carries its R10.3 data under R10.3 (`Env.StepFF_m490B`). -/
def Env.DropRow_m72D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat) :
    Prop :=
  Env.DropRow_m70D D Δ Γ Env.rlTrueCount Ω i ∨
  (∃ Ω', Env.FoldWrapVStepEC_m72D Value.HoldsOpenMb D Δ Γ Ω Ω' ∧
    (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω')) ∨
  (∃ Ω' j π, Env.FoldWrapVAtEC_m72D (fun _ => True) D Δ Γ Ω Ω' j π ∧
    Env.WrapSiteOpen_m72D Ω j π ∧ (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω')) ∨
  (∃ Ω' j π, Env.FoldArlWrapAt_m72D D Δ Γ Ω Ω' j π ∧ Env.WrapSiteOpen_m72D Ω j π ∧
    (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω'))

/-- **Every row gives a composite REAL step lowering the measure** (proved). -/
theorem Env.DropRow_m72D.step {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hcur : i < Ω.curFrame.bindings.length)
    (h : Env.DropRow_m72D D Δ Γ Ω i) :
    ∃ Ω', Relation.TransGen (Env.RealStepClass_m72D D Δ Γ) Ω Ω' ∧ Env.realLt3_m72D Ω' Ω := by
  rcases h with h | ⟨Ω', hst, -⟩ | ⟨Ω', j, π, hst, hop, -⟩ | ⟨Ω', j, π, hst, hop, -⟩
  · obtain ⟨Ω', hst, hlt⟩ := h.step hs hcur
    exact ⟨Ω', Env.RealStepClass_m71D.transGen_m72D (Env.RealStepClass_m68D.transGen_m71D hst),
      hlt.toLt3_m72D⟩
  · obtain ⟨j, π, hat⟩ := hst
    exact ⟨Ω', .single (.wrapEC ⟨j, π, hat.mono fun _ _ => trivial⟩),
      Env.realLt3_m72D.of_openMb (Env.FoldWrapVStepEC_m72D.openMbCount_lt_m72D ⟨j, π, hat⟩)⟩
  · exact ⟨Ω', .single (.wrapEC ⟨j, π, hst⟩), hst.realLt3_m72D hop⟩
  · exact ⟨Ω', .single (.old (.old (.arl hst.toStep))), hst.realLt3_m72D hop⟩

/-- **The selection obligation with the rows of round m72D (open).** As `Env.DropSelect_m71D`,
    with the rows of `Env.DropRow_m72D`. Verdict: **UNKNOWN** (`reports/bc3-wD-m72.md`, S1).
    Round m73D: proved from `Env.RealState_m68D` and the four named open cases of the descent
    (`Env.dropSelect_of_open_m73D`, `Env.DropOpenAll_m73D`: nested folded ADT, live reservation,
    virtual-loan subject under RightForget, Dead-Right at a conditional;
    `reports/bc3-wD-m73.md`). -/
def Env.DropSelect_m72D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
    Ω.bindings[i]? = some (.named x, root) → i < Ω.curFrame.bindings.length →
    root.LandSubjectAt P a → a ∈ Ω.hidden → ¬ root.LandedAt D Ω P a → u.LandNode_m62D a →
    root.FoldedSpineAlong P →
    Value.FoldDrop_m70D D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
    ∃ j, j < Ω.curFrame.bindings.length ∧ Env.DropRow_m72D D Δ Γ Ω j

/-- Round m70D's selection (at `μ₂ = rlTrueCount`) is an instance. -/
theorem Env.DropSelect_m70D.toM72D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.DropSelect_m70D D Δ Γ Env.rlTrueCount Ω) : Env.DropSelect_m72D D Δ Γ Ω :=
  fun i x root P a u hb hi hl ha hla hun hsp hdrop => by
    obtain ⟨j, hj, hrow⟩ := h i x root P a u hb hi hl ha hla hun hsp hdrop
    exact ⟨j, hj, .inl hrow⟩

/-- **Assembly: the coverage from the selection on fold drops** (proved). -/
theorem Env.realCover_of_dropSelect_m72D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hsel : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.DropSelect_m72D D Δ Γ Ω) :
    Env.RealCover_m72D D Δ Γ Env.realLt3_m72D Ω₀ := by
  intro Ω hI hrel hn
  have hs := hI.realState_m68D
  have hex : ∃ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
      Ω.bindings[i]? = some (.named x, root) ∧ root.LandSubjectAt P a ∧
      i < Ω.curFrame.bindings.length ∧ a ∈ Ω.hidden ∧ ¬ root.LandedAt D Ω P a := by
    by_contra hno
    exact hn fun i x root P a hb hl hi ha => by
      by_contra hla
      exact hno ⟨i, x, root, P, a, hb, hl, hi, ha, hla⟩
  obtain ⟨i, x, root, P, a, hb, hl, hi, ha, hla⟩ := hex
  obtain ⟨hsp, u, hun, hdrop⟩ := Env.unrealized_foldDrop_m70D hs.1.toWellFormed hs.2.1
    hs.2.2.2.2.2.2.2 hb hl ha hla
  obtain ⟨j, hj, hrow⟩ := hsel Ω hI hrel hn i x root P a u hb hi hl ha hla hun hsp hdrop
  exact hrow.step hs hj

/-- **The hidden phase of REAL from the selection with the rows of round m72D** (proved; the open
    parts are the two named obligations `Env.DropSelect_m72D` and `Env.RealStepKeeps_m72D`). -/
theorem Env.hiddenPhase_of_dropSelect_m72D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hsel : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.DropSelect_m72D D Δ Γ Ω)
    (hkeep : Env.RealStepKeeps_m72D D Δ Γ) (h₀ : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
      Env.RealRel_m68D Ω₀ Ω' ∧ Env.HiddenRealized_m65D D Ω' :=
  Env.hiddenPhase_of_cover_m72D Env.realLt3_m72D Env.realLt3_m72D.wf
    (Env.realCover_of_dropSelect_m72D hsel) hkeep h₀

end BorrowCheck.LLBCA

end
