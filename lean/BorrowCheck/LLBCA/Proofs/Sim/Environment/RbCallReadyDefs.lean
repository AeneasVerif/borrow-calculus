module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterNFSynWrite354
public import BorrowCheck.LLBCA.EvalRvalue

@[expose] public section

/-! # Call-entry readiness for reserved-borrow subjects (`Env.RbCallReady`)

Proof-only. Current-frame reserved borrows with `β₀ ≠ α₀` and hidden initial lifetime `α₀`
(`Value.RbNeAt_m402A`) must be off the folded spine or inside a fold hiding their anchor chain
before pushing a callee frame, so `Env.OuterNFSyn_m349I` holds at `callee_entry`. Unlike
`Env.CallReadySyn_m411A`, this predicate is `Γ`-independent (it asks `a ∈ Ω.hidden` rather than
`a ∉ Γ.frozen`).

Here: the definition and its transports across held-stack shifts, move-out / move-push, and
function-pointer operand evaluation. The realization pass establishing it (`Env.SimInvariant.rbRealize`)
and its preservation under `Env.RealStepClass_m75D` live in `Environment/RbRealize.lean`.
-/

namespace BorrowCheck.LLBCA

/-- Proof-only: every current-frame reserved borrow with `β₀ ≠ a` and hidden initial lifetime
    `a ∈ Ω.hidden` is off its binding's folded spine or inside a folded value hiding `a` or a
    member of `a`'s anchor chain. -/
def Env.RbCallReady (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
    i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
    root.RbNeAt_m402A P a → a ∈ Ω.hidden →
    ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong Ω P a

/-- A moved-out `⊥` leaf holds no `RbNeAt_m402A` subject. -/
theorem Value.bot_none_not_rbNeAt {τ : BC.Ty} {P : PathElems} {a : Lifetime} :
    ¬ (Value.bot none τ).RbNeAt_m402A P a := by
  rintro ⟨_, _, _, _, _, _, _, _, _, hr, -⟩
  cases P with
  | nil => cases hr.det (.base rfl rfl)
  | cons e P =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      cases e with
      | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt] at hc

/-- **`Env.RbCallReady` across a change of the held values** with the same hidden lifetimes and
    anchor pairs (twin of `Env.CallReadySyn_m411A.heldShift_m411A`). -/
theorem Env.RbCallReady.heldShift {held held' : List Value} {Ω : Env}
    (h : Env.RbCallReady (Env.consAnonList held Ω))
    (hH : ∀ a, a ∈ (Env.consAnonList held' Ω).hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList held' Ω).anchors ↔ p ∈ (Env.consAnonList held Ω).anchors) :
    Env.RbCallReady (Env.consAnonList held' Ω) := by
  intro j x r P a hj hb hs ha
  by_cases hjl : j < held'.length
  · rw [Env.consAnonList_bindings_getElem?_lt hjl] at hb
    cases hb
  · have hb' : (Env.consAnonList held Ω).bindings[(j - held'.length) + held.length]? =
        some (.named x, r) := by
      rw [Env.consAnonList_bindings_getElem?_add]
      rw [show j = (j - held'.length) + held'.length by omega,
        Env.consAnonList_bindings_getElem?_add] at hb
      exact hb
    have hj' : (j - held'.length) + held.length <
        (Env.consAnonList held Ω).curFrame.bindings.length := by
      rw [Env.consAnonList_curFrame_length] at hj ⊢
      omega
    rcases h _ x r P a hj' hb' hs ((hH a).mp ha) with h1 | h2
    · exact .inl h1
    · exact .inr (h2.of_chain_m354A fun b =>
        (Env.chain_congr_perm (fun c => (hH c).symm) (fun p => (hA p).symm) b).subset)

/-- **`Env.RbCallReady` across a move-out to the held stack** (twin of
    `Env.CallReadySyn_m411A.movePush_m411A`). -/
theorem Env.RbCallReady.movePush {E E' : Env} {π : Path} {old : Value} {τ : BC.Ty}
    (h : Env.RbCallReady E) (hr : EnvRead E π old) (hw : EnvWrite E π (.bot none τ) E')
    (hH : ∀ a, a ∈ (Env.consAnon old E').hidden ↔ a ∈ E.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon old E').anchors ↔ p ∈ E.anchors) :
    Env.RbCallReady (Env.consAnon old E') := by
  have hC : ∀ a, Env.chain E a ⊆ Env.chain (Env.consAnon old E') a := fun a =>
    (Env.chain_congr_perm (fun b => (hH b).symm) (fun p => (hA p).symm) a).subset
  obtain ⟨hl, hwr, rfl⟩ := hw
  obtain ⟨hl', hrd⟩ := hr
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  intro j x root P α₀ hj hb hs ha
  have ha₀ : α₀ ∈ E.hidden := (hH α₀).mp ha
  cases j with
  | zero =>
      simp only [Env.bindings_consAnon, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq, reduceCtorEq, false_and] at hb
  | succ j =>
      simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons,
        Nat.add_lt_add_iff_right] at hj
      simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
      rw [Env.curFrame_bindings_length_update] at hj
      rw [Env.bindings_update E _ _ hget] at hb
      by_cases hji : j = π.pos
      · subst hji
        rw [List.getElem?_set_self hlt] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        by_cases hWP : π.projs <+: P
        · obtain ⟨Y, rfl⟩ := hWP
          obtain ⟨n, hrn, hn⟩ := Value.RbNeAt_m402A.split hs
          obtain ⟨w, hrw, hwn⟩ := Read.split hrn
          obtain rfl := Read.det hrw hwr.readback
          exact absurd (Value.RbNeAt_m402A.append hwn hn) Value.bot_none_not_rbNeAt
        · have hs₀ : r₀.RbNeAt_m402A P α₀ :=
            Value.RbNeAt_m402A.write hs (Write.reverse_tuD hwr hrd) hWP
          rcases Value.synLanded_write_m354A hwr hrd hWP (h _ x r₀ P α₀ hj hget hs₀ ha₀) with
            h1 | h3
          · exact .inl h1
          · exact .inr (h3.of_chain_m354A hC)
      · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
        rcases h j x root P α₀ hj hb hs ha₀ with h1 | h3
        · exact .inl h1
        · exact .inr (h3.of_chain_m354A hC)

/-- **`Env.RbCallReady` across an in-place move-out** overwriting a place with `⊥` (twin of
    `Env.CallReady.moveOut_m407B`). -/
theorem Env.RbCallReady.moveOut {Ω Ω' : Env} {π : Path} {old : Value} {τ : BC.Ty}
    (h : Env.RbCallReady Ω) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π (.bot none τ) Ω')
    (hH : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω'.hidden) (hA : ∀ p, p ∈ Ω.anchors ↔ p ∈ Ω'.anchors) :
    Env.RbCallReady Ω' := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain Ω' a := fun a =>
    (Env.chain_congr_perm hH hA a).subset
  obtain ⟨hl, hwr, rfl⟩ := hw
  obtain ⟨hl', hrd⟩ := hr
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  intro j x root P α₀ hj hb hs ha
  rw [Env.curFrame_bindings_length_update] at hj
  rw [Env.bindings_update Ω _ _ hget] at hb
  have ha₀ : α₀ ∈ Ω.hidden := (hH α₀).mpr ha
  by_cases hji : j = π.pos
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    by_cases hWP : π.projs <+: P
    · obtain ⟨Y, rfl⟩ := hWP
      obtain ⟨n, hrn, hn⟩ := Value.RbNeAt_m402A.split hs
      obtain ⟨w, hrw, hwn⟩ := Read.split hrn
      obtain rfl := Read.det hrw hwr.readback
      exact absurd (Value.RbNeAt_m402A.append hwn hn) Value.bot_none_not_rbNeAt
    · have hs₀ : r₀.RbNeAt_m402A P α₀ :=
        Value.RbNeAt_m402A.write hs (Write.reverse_tuD hwr hrd) hWP
      rcases Value.synLanded_write_m354A hwr hrd hWP (h _ x r₀ P α₀ hj hget hs₀ ha₀) with
        h1 | h3
      · exact .inl h1
      · exact .inr (h3.of_chain_m354A hC)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    rcases h j x root P α₀ hj hb hs ha₀ with h1 | h3
    · exact .inl h1
    · exact .inr (h3.of_chain_m354A hC)

/-- **`Env.RbCallReady` across evaluation of a function-pointer operand** (twin of
    `Env.CallReady.evalOpFnPtr_m407B`). -/
theorem Env.RbCallReady.evalOpFnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γw : BC.LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {f : String} {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (h : Env.RbCallReady Ω) (he : EvalOp D Δ Γw Ω op (.fnPtr f τs τ_fn τ_fn_0) Ω') :
    Env.RbCallReady Ω' := by
  cases he with
  | copy _ _ _ hout =>
      subst hout
      exact h
  | lit _ hv | literalValue _ hv | tuple _ hv | cons _ hv => cases hv
  | move _ hp _ _ hw =>
      cases hp with
      | base _ hl hpe =>
          have hr := hpe.read_endpoint (.base hl (.base rfl rfl))
          exact h.moveOut hr hw
            (fun a => by
              have h' := Env.mem_hidden_movePlace hr hw (by simp [Value.hidden]) rfl a
              simpa [Env.hidden_consAnon, Value.hidden] using h'.symm)
            (fun p => by
              have h' := Env.anchors_movePlace hr hw (by simp [Value.hidden]) p
              simpa [Env.anchors_consAnon, Value.anchorList, Value.folds] using h'.symm)

end BorrowCheck.LLBCA

end
