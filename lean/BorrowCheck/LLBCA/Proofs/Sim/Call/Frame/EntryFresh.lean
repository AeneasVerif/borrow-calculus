module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedNormalize
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.TargetSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealPayload

/-!
# A lifetime no hard head carries, across operand evaluation

The depth-0 carry of a callee body tracks, for the caller's frame, the lifetimes `F` that the
caller makes live just before the call (the fresh `γ` of `Eval-CallPtr`). Its entry obligation is
vacuous when no node of the caller's environment at the callee's entry has a hard initial
lifetime in `F`, and no mutable borrow there has its initial lifetime in `F`. The caller evaluates
the arguments in a context where `γ` is live, so validity does not exclude `γ`; but operand
evaluation creates no hard head: a move leaves a `⊥`, a copy only duplicates shared views.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only: no node of `v` has the hard initial lifetime `a` (`Value.hardInitLfts`), and no
    mutable borrow of `v` has the initial lifetime `a`. -/
def Value.AvoidsHard (a : Lifetime) (v : Value) : Prop :=
  ∀ P c, Read v P c → a ∉ c.hardInitLfts ∧ ∀ ℓ α τ_p_0 τ_p w, c ≠ .mutBorrow ℓ a α τ_p_0 τ_p w

theorem Value.AvoidsHard.read {a : Lifetime} {v c : Value} {P : PathElems}
    (h : v.AvoidsHard a) (hr : Read v P c) : c.AvoidsHard a :=
  fun Q d hd => h (P ++ Q) d (hr.append hd)

/-- A node whose head avoids `a` and whose children avoid `a` avoids `a`. -/
theorem Value.AvoidsHard.of_children {a : Lifetime} {v : Value}
    (hhead : a ∉ v.hardInitLfts ∧ ∀ ℓ α τ_p_0 τ_p w, v ≠ .mutBorrow ℓ a α τ_p_0 τ_p w)
    (hch : ∀ e c, v.childAt e = some c → c.AvoidsHard a) : v.AvoidsHard a := by
  intro P c hr
  cases P with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact hhead
  | cons e P =>
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      exact hch e d hd P c hdr

/-- No hard head pending in a context where `a` is dead: `a` is avoided. -/
theorem Value.AvoidsHard.of_noHardPendingIn {Ξ : BC.LftCtx} {a : Lifetime} {v : Value}
    (h : v.NoHardPendingIn Ξ) (ha : ¬ BC.LftLive Ξ a) : v.AvoidsHard a := by
  intro P c hr
  have hc := h.read hr
  refine ⟨fun hm => ?_, fun ℓ α τ_p_0 τ_p w he => ?_⟩
  · cases c with
    | mutLoan =>
        simp only [Value.hardInitLfts, Finset.mem_singleton] at hm
        subst hm
        exact ha hc.1
    | virtualMutLoan =>
        simp only [Value.hardInitLfts, Finset.mem_singleton] at hm
        subst hm
        exact ha hc.1
    | resLoan res =>
        cases res with
        | false =>
            simp only [Value.hardInitLfts, Finset.mem_singleton, Bool.false_eq_true, if_false]
              at hm
            subst hm
            exact ha hc.2.1
        | true =>
            simp only [Value.hardInitLfts, Finset.mem_singleton, Finset.mem_insert, if_true]
              at hm
            rcases hm with rfl | rfl
            · exact ha hc.1
            · exact ha hc.2.1
    | resBorrow =>
        simp only [Value.hardInitLfts, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact ha hc.1
        · exact ha hc.2.2
    | cyclicResLoan =>
        simp only [Value.hardInitLfts, Finset.mem_singleton] at hm
        subst hm
        exact ha hc.1
    | cyclicResBorrow =>
        simp only [Value.hardInitLfts, Finset.mem_singleton] at hm
        subst hm
        exact ha hc
    | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | activatedResLoan | activatedResBorrow | box | adt | variants | bot | fnPtr | ifThenElse =>
        simp [Value.hardInitLfts] at hm
  · subst he
    exact ha hc.1

/-- A write of a value avoiding `a` into a value avoiding `a`. -/
theorem Value.AvoidsHard.write {a : Lifetime} {v new out : Value} {P : PathElems}
    (h : v.AvoidsHard a) (hnew : new.AvoidsHard a) (hw : Write v P new out) :
    out.AvoidsHard a := by
  intro R r hr
  rcases hw.read_cases hr with ⟨-, hs⟩ | ⟨S, -, hs⟩ | ⟨S, -, hne, old, hold, hwo⟩
  · exact h R r hs
  · exact hnew S r hs
  · obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨hh, hm⟩ := h R old hold
    refine ⟨by rwa [hwo.hardInitLfts_cons], fun ℓ α τ_p_0 τ_p w he => ?_⟩
    subst he
    obtain ⟨w₀, rfl, -⟩ := hwo.cons_inv_mutBorrow
    exact hm ℓ α τ_p_0 τ_p w₀ rfl

/-- A leaf avoids every lifetime it does not carry as a hard head. -/
private theorem Value.AvoidsHard.leaf {a : Lifetime} {v : Value}
    (hhead : a ∉ v.hardInitLfts ∧ ∀ ℓ α τ_p_0 τ_p w, v ≠ .mutBorrow ℓ a α τ_p_0 τ_p w)
    (hleaf : ∀ e, v.childAt e = none) : v.AvoidsHard a :=
  Value.AvoidsHard.of_children hhead fun e c hc => by rw [hleaf e] at hc; cases hc

/-- A child avoids what its parent avoids. -/
private theorem Value.AvoidsHard.child {a : Lifetime} {v c : Value} {e : PathElem}
    (h : v.AvoidsHard a) (hc : v.childAt e = some c) : c.AvoidsHard a :=
  h.read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

/-- A copy creates no hard head: it duplicates the shared views and the copyable leaves. -/
theorem Copy.avoidsHard {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a : Lifetime}
    {v v' : Value} (h : Copy D Δ Γ v v') (hv : v.AvoidsHard a) : v'.AvoidsHard a := by
  induction h with
  | var hv₀ hv' _ _ ih =>
      subst hv₀ hv'
      refine Value.AvoidsHard.of_children ⟨by simp [Value.hardInitLfts], by simp⟩
        fun e c hc => ?_
      cases e with
      | var =>
          simp [Value.childAt] at hc
          subst hc
          exact ih (hv.child (e := .var) rfl)
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | lit _ hv' | literalValue _ hv' | shrBorrow _ hv' | symbolicElim _ hv' | fnPtr _ hv' =>
      subst hv'
      exact Value.AvoidsHard.leaf ⟨by simp [Value.hardInitLfts], by simp⟩
        fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt]
  | tuple hv₀ hv' hlen _ ih =>
      subst hv₀ hv'
      refine Value.AvoidsHard.of_children ⟨by simp [Value.hardInitLfts], by simp⟩
        fun e c hc => ?_
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          have hi' : i < _ := hlen ▸ hi
          exact ih i hi' (hv.child (e := .field i)
            (by simp only [Value.childAt]; exact List.getElem?_eq_getElem hi'))
      | _ => simp [Value.childAt] at hc
  | adt hv₀ hv' hlen _ _ _ _ _ _ _ _ ih =>
      subst hv₀ hv'
      refine Value.AvoidsHard.of_children ⟨by simp [Value.hardInitLfts], by simp⟩
        fun e c hc => ?_
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          have hi' : i < _ := hlen ▸ hi
          exact ih i hi' (hv.child (e := .field i)
            (by simp only [Value.childAt]; exact List.getElem?_eq_getElem hi'))
      | _ => simp [Value.childAt] at hc
  | adtVariants hv₀ hv' hlen _ _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv₀ hv'
      refine Value.AvoidsHard.of_children ⟨by simp [Value.hardInitLfts], by simp⟩
        fun e c hc => ?_
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          have hi' : i < _ := hlen ▸ hi
          exact ih i hi' (hv.child (e := .field i)
            (by simp only [Value.childAt]; exact List.getElem?_eq_getElem hi'))
      | _ => simp [Value.childAt] at hc
  | variantsSkip hv₀ _ ih =>
      subst hv₀
      refine ih (Value.AvoidsHard.of_children ⟨by simp [Value.hardInitLfts], by simp⟩
        fun e c hc => hv.child (e := e) ?_)
      cases e with
      | field i =>
          simp only [Value.childAt] at hc ⊢
          exact hc
      | _ => simp [Value.childAt] at hc
  | shrLoan hv₀ _ ih | virtualMutLoanSkip hv₀ _ ih | fakeMutLoanSkip hv₀ _ ih
  | activatedResBorrowSkip hv₀ _ ih | activatedResLoanSkip hv₀ _ ih =>
      subst hv₀
      exact ih (hv.child (e := .loan) rfl)
  | botSkip hv₀ _ ih =>
      subst hv₀
      exact ih (hv.child (e := .bot) rfl)
  | deadMutBorrowSkip hv₀ _ ih =>
      subst hv₀
      exact ih (hv.child (e := .bot) rfl)
  | deadShrBorrowSkip hv₀ _ ih =>
      subst hv₀
      exact ih (hv.child (e := .bot) rfl)
  | ifThenElseSkip hv₀ _ ih =>
      subst hv₀
      exact ih (hv.child (e := .ifThenElse) rfl)
  | ifThenElse hv₀ hv' _ _ _ ih =>
      subst hv₀ hv'
      refine Value.AvoidsHard.of_children ⟨by simp [Value.hardInitLfts], by simp⟩
        fun e c hc => ?_
      cases e with
      | ifThenElse =>
          simp [Value.childAt] at hc
          subst hc
          exact ih (hv.child (e := .ifThenElse) rfl)
      | deref | loan | cycle | bot | var | field => simp [Value.childAt] at hc

/-- Proof-only: every binding of `Ω` avoids `a`. -/
def Env.AvoidsHard (a : Lifetime) (Ω : Env) : Prop :=
  ∀ b ∈ Ω.bindings, b.2.AvoidsHard a

theorem Env.AvoidsHard.envRead {a : Lifetime} {Ω : Env} {π : Path} {v : Value}
    (h : Ω.AvoidsHard a) (hr : EnvRead Ω π v) : v.AvoidsHard a := by
  cases hr with
  | base hl hrd =>
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
      exact (h b (List.mem_of_getElem? hb)).read hrd

theorem Env.AvoidsHard.write {a : Lifetime} {Ω Ω' : Env} {π : Path} {new : Value}
    (h : Ω.AvoidsHard a) (hnew : new.AvoidsHard a) (hw : EnvWrite Ω π new Ω') :
    Ω'.AvoidsHard a := by
  intro b hb
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
  obtain ⟨b₀, r, out, hr, hout, hwr⟩ := hw.binding_cases
  by_cases hip : i = π.pos
  · subst hip
    rw [hout] at hi
    cases hi
    exact (h _ (List.mem_of_getElem? hr)).write hnew hwr
  · rw [hw.bindings_getElem?_ne hip] at hi
    exact h b (List.mem_of_getElem? hi)

theorem Env.AvoidsHard.consAnonList {a : Lifetime} {vs : List Value} {Ω : Env} :
    (Env.consAnonList vs Ω).AvoidsHard a ↔ (∀ v ∈ vs, v.AvoidsHard a) ∧ Ω.AvoidsHard a := by
  simp only [Env.AvoidsHard, Env.bindings_consAnonList, List.mem_append, List.mem_map]
  constructor
  · intro h
    exact ⟨fun v hv => h _ (.inl ⟨v, hv, rfl⟩), fun b hb => h b (.inr hb)⟩
  · rintro ⟨h₁, h₂⟩ b (⟨v, hv, rfl⟩ | hb)
    · exact h₁ v hv
    · exact h₂ b hb

/-- The sequence of operand evaluations of a tuple or a constructor, the evaluated components
    held in anonymous bindings, keeps avoiding `a`. -/
theorem EvalOp.avoidsHard_seq {a : Lifetime} {Ω : Env} {ops : List BC.Operand}
    {vs : List Value} {Ωs : List Env} (henvs : Ωs.length = ops.length + 1) (h0 : Ωs[0] = Ω)
    (hvalues : vs.length = ops.length)
    (ih : ∀ (i : Nat) (hi : i < ops.length),
      (Env.consAnonList (vs.take i).reverse Ωs[i]).AvoidsHard a →
        (vs[i]'(by omega)).AvoidsHard a ∧
          (Env.consAnonList (vs.take i).reverse Ωs[i + 1]).AvoidsHard a)
    (hΩ : Ω.AvoidsHard a) :
    (∀ j (hj : j < vs.length), vs[j].AvoidsHard a) ∧ (Ωs[ops.length]'(by omega)).AvoidsHard a := by
  have key : ∀ i (hi : i ≤ ops.length), (∀ j (hj : j < i), (vs[j]'(by omega)).AvoidsHard a) ∧
      (Ωs[i]'(by omega)).AvoidsHard a := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨fun j hj => absurd hj (Nat.not_lt_zero _), by rw [h0]; exact hΩ⟩
    | succ i ihi =>
        intro hi
        obtain ⟨hvs, hΩi⟩ := ihi (by omega)
        have hin : (Env.consAnonList (vs.take i).reverse (Ωs[i]'(by omega))).AvoidsHard a := by
          refine Env.AvoidsHard.consAnonList.mpr ⟨fun v hv => ?_, hΩi⟩
          rw [List.mem_reverse] at hv
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
          rw [List.getElem_take]
          exact hvs j (by simp only [List.length_take] at hj; omega)
        obtain ⟨h1, h2⟩ := ih i (by omega) hin
        refine ⟨fun j hj => ?_, (Env.AvoidsHard.consAnonList.mp h2).2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hvs j hj
        · exact h1
  exact ⟨fun j hj => (key ops.length le_rfl).1 j (by omega), (key ops.length le_rfl).2⟩

/-- **Operand evaluation creates no hard head**: from an environment avoiding `a`, the evaluated
    value and the resulting environment avoid `a`. -/
theorem EvalOp.avoidsHard {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a : Lifetime}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value} (h : EvalOp D Δ Γ Ω op v Ω')
    (hΩ : Ω.AvoidsHard a) : v.AvoidsHard a ∧ Ω'.AvoidsHard a := by
  induction h with
  | move _ hp _ _ hw =>
      obtain ⟨ρ, hr⟩ := hp.envRead
      exact ⟨hΩ.envRead hr, hΩ.write (Value.AvoidsHard.leaf
        ⟨by simp [Value.hardInitLfts], by simp⟩ fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt]) hw⟩
  | copy _ hp hc hΩ' =>
      subst hΩ'
      obtain ⟨ρ, hr⟩ := hp.envRead
      exact ⟨hc.avoidsHard (hΩ.envRead hr), hΩ⟩
  | lit _ hv hΩ' =>
      subst hv hΩ'
      exact ⟨Value.AvoidsHard.leaf ⟨by simp [Value.hardInitLfts], by simp⟩
        fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt], hΩ⟩
  | literalValue _ hv hΩ' =>
      subst hv hΩ'
      exact ⟨Value.AvoidsHard.leaf ⟨by simp [Value.hardInitLfts], by simp⟩
        fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt], hΩ⟩
  | @tuple Ω₀ _ v₀ Ω₁ ops vs Ωs _ hv henvs h0 hlast hvalues _ ih =>
      obtain ⟨hvs, hΩ₁⟩ := EvalOp.avoidsHard_seq henvs h0 hvalues ih hΩ
      subst hv
      refine ⟨Value.AvoidsHard.of_children ⟨by simp [Value.hardInitLfts], by simp⟩
        fun e c hc => ?_, by rw [← hlast]; exact hΩ₁⟩
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact hvs i hi
      | _ => simp [Value.childAt] at hc
  | cons _ hv henvs h0 _ _ _ _ _ _ _ hvalues _ hlast ih =>
      obtain ⟨hvs, hΩ₁⟩ := EvalOp.avoidsHard_seq henvs h0.symm hvalues ih hΩ
      subst hv
      refine ⟨Value.AvoidsHard.of_children ⟨by simp [Value.hardInitLfts], by simp⟩
        fun e c hc => ?_, by rw [← hlast]; exact hΩ₁⟩
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact hvs i hi
      | _ => simp [Value.childAt] at hc

/-- A read outside the current frame reads a binding of the outer frames. -/
theorem Env.AvoidsHard.envRead_outside {a : Lifetime} {Ω : Env} {π : Path} {v : Value}
    (h : Ω.outFrames.AvoidsHard a) (hr : EnvRead Ω π v) (hout : Ω.OutsideCurFrame π) :
    v.AvoidsHard a := by
  cases hr with
  | base hl hrd =>
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
      rw [Env.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hb
      exact (h b (by rw [Env.outFrames_bindings]; exact List.mem_of_getElem? hb)).read hrd

namespace Call

/-- **Entry vacuity of the caller kill-steps**: no mutable borrow outside the current frame has
    an initial lifetime the outer frames avoid. -/
theorem Env.CallerKillSteps.of_avoidsHard {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω : Env}
    (h : ∀ a ∈ F, Ω.outFrames.AvoidsHard a) : Env.CallerKillSteps D Δ G F Θ Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr _ hout hF
  exact absurd rfl (((h α₀ hF).envRead_outside hr hout [] _ (.base rfl rfl)).2 ℓ α τ_p_0 τ_p w)

/-- **Entry vacuity of the reveal payload**: no node of the outer frames has a hard initial
    lifetime they avoid. -/
theorem Env.RevealPayload.of_avoidsHard {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} (h : ∀ a ∈ F, Ω.outFrames.AvoidsHard a) :
    Env.RevealPayload D Δ G F Ω := by
  intro x root Q₀ e R y c u hmem _ hy _ hyc hu _ _ ⟨a, ha, haF⟩
  have hroot := h a haF _ hmem
  exact absurd ha (hroot _ u (hy.append (Read.cons_iff.mpr ⟨c, hyc, hu⟩))).1

end Call

end BorrowCheck.LLBCA

end
