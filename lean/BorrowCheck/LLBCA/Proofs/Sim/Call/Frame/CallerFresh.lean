module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EntryFresh
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.RestoreFresh

/-!
# The depth-0 carry of a callee body, at the caller's bindings

A callee body's carry at depth `0` (`Env.KillCarry` at `k = 0`) gives, for the frames below the
callee's current one, the kill-steps of the mutable borrows and the covers of the other nodes whose
(hard) initial lifetime is tracked. Read at the named bindings of those frames, they are the
container facts `Value.FreshCovered`. Their entry obligation is vacuous for lifetimes no hard head
of the caller carries (`Env.AvoidsHard`), which the evaluation of the arguments keeps. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m39, w3): no mutable borrow of `v` has the view `a`. -/
def Value.AvoidsView (a : Lifetime) (v : Value) : Prop :=
  ∀ P c, Read v P c → ∀ ℓ α₀ τ_p_0 τ_p w, c ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w

theorem Value.AvoidsView.read {a : Lifetime} {v c : Value} {P : PathElems}
    (h : v.AvoidsView a) (hr : Read v P c) : c.AvoidsView a :=
  fun Q d hd => h (P ++ Q) d (hr.append hd)

theorem Value.AvoidsView.of_children {a : Lifetime} {v : Value}
    (hhead : ∀ ℓ α₀ τ_p_0 τ_p w, v ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hch : ∀ e c, v.childAt e = some c → c.AvoidsView a) : v.AvoidsView a := by
  intro P c hr
  cases P with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact hhead
  | cons e P =>
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      exact hch e d hd P c hdr

theorem Value.AvoidsView.write {a : Lifetime} {v new out : Value} {P : PathElems}
    (h : v.AvoidsView a) (hnew : new.AvoidsView a) (hw : Write v P new out) :
    out.AvoidsView a := by
  intro R r hr
  rcases hw.read_cases hr with ⟨-, hs⟩ | ⟨S, -, hs⟩ | ⟨S, -, hne, old, hold, hwo⟩
  · exact h R r hs
  · exact hnew S r hs
  · obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hne
    intro ℓ α₀ τ_p_0 τ_p w he
    subst he
    obtain ⟨w₀, rfl, -⟩ := hwo.cons_inv_mutBorrow
    exact h R _ hold ℓ α₀ τ_p_0 τ_p w₀ rfl

private theorem Value.AvoidsView.leaf {a : Lifetime} {v : Value}
    (hhead : ∀ ℓ α₀ τ_p_0 τ_p w, v ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hleaf : ∀ e, v.childAt e = none) : v.AvoidsView a :=
  Value.AvoidsView.of_children hhead fun e c hc => by rw [hleaf e] at hc; cases hc

private theorem Value.AvoidsView.child {a : Lifetime} {v c : Value} {e : PathElem}
    (h : v.AvoidsView a) (hc : v.childAt e = some c) : c.AvoidsView a :=
  h.read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

/-- A copy creates no mutable borrow. -/
theorem Copy.avoidsView {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a : Lifetime}
    {v v' : Value} (h : Copy D Δ Γ v v') (hv : v.AvoidsView a) : v'.AvoidsView a := by
  induction h with
  | var hv₀ hv' _ _ ih =>
      subst hv₀ hv'
      refine Value.AvoidsView.of_children (by simp) fun e c hc => ?_
      cases e with
      | var =>
          simp [Value.childAt] at hc
          subst hc
          exact ih (hv.child (e := .var) rfl)
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | lit _ hv' | literalValue _ hv' | shrBorrow _ hv' | symbolicElim _ hv' | fnPtr _ hv' =>
      subst hv'
      exact Value.AvoidsView.leaf (by simp)
        fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt]
  | tuple hv₀ hv' hlen _ ih =>
      subst hv₀ hv'
      refine Value.AvoidsView.of_children (by simp) fun e c hc => ?_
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
      refine Value.AvoidsView.of_children (by simp) fun e c hc => ?_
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
      refine Value.AvoidsView.of_children (by simp) fun e c hc => ?_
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
      refine ih (Value.AvoidsView.of_children (by simp) fun e c hc => ?_)
      cases e with
      | field i => exact hv.child (e := .field i) (by simpa [Value.childAt] using hc)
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
      refine Value.AvoidsView.of_children (by simp) fun e c hc => ?_
      cases e with
      | ifThenElse =>
          simp [Value.childAt] at hc
          subst hc
          exact ih (hv.child (e := .ifThenElse) rfl)
      | deref | loan | cycle | bot | var | field => simp [Value.childAt] at hc

/-- Proof-only (round m39, w3): every binding of `Ω` avoids the view `a`. -/
def Env.AvoidsViewB (a : Lifetime) (Ω : Env) : Prop :=
  ∀ b ∈ Ω.bindings, b.2.AvoidsView a

theorem Env.AvoidsViewB.envRead {a : Lifetime} {Ω : Env} {π : Path} {v : Value}
    (h : Ω.AvoidsViewB a) (hr : EnvRead Ω π v) : v.AvoidsView a := by
  cases hr with
  | base hl hrd =>
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
      exact (h b (List.mem_of_getElem? hb)).read hrd

theorem Env.AvoidsViewB.write {a : Lifetime} {Ω Ω' : Env} {π : Path} {new : Value}
    (h : Ω.AvoidsViewB a) (hnew : new.AvoidsView a) (hw : EnvWrite Ω π new Ω') :
    Ω'.AvoidsViewB a := by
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

theorem Env.AvoidsViewB.consAnonList {a : Lifetime} {vs : List Value} {Ω : Env} :
    (Env.consAnonList vs Ω).AvoidsViewB a ↔ (∀ v ∈ vs, v.AvoidsView a) ∧ Ω.AvoidsViewB a := by
  simp only [Env.AvoidsViewB, Env.bindings_consAnonList, List.mem_append, List.mem_map]
  constructor
  · intro h
    exact ⟨fun v hv => h _ (.inl ⟨v, hv, rfl⟩), fun b hb => h b (.inr hb)⟩
  · rintro ⟨h₁, h₂⟩ b (⟨v, hv, rfl⟩ | hb)
    · exact h₁ v hv
    · exact h₂ b hb

/-- A valid environment avoids every view dead in its context. -/
theorem Env.AvoidsViewB.of_allValid {Ξ : BC.LftCtx} {a : Lifetime} {Ω : Env}
    (h : ∀ b ∈ Ω.bindings, b.2.AllValidLifetimes Ξ) (ha : ¬ BC.LftLive Ξ a) :
    Ω.AvoidsViewB a := by
  intro b hb P c hr ℓ α₀ τ_p_0 τ_p w he
  subst he
  have hc := Value.AllValidLifetimes.read (h b hb) hr
  rcases hc.2.1 with h0 | h1
  · cases h0
  · exact ha h1

theorem EvalOp.avoidsView_seq {a : Lifetime} {Ω : Env} {ops : List BC.Operand}
    {vs : List Value} {Ωs : List Env} (henvs : Ωs.length = ops.length + 1) (h0 : Ωs[0] = Ω)
    (hvalues : vs.length = ops.length)
    (ih : ∀ (i : Nat) (hi : i < ops.length),
      (Env.consAnonList (vs.take i).reverse Ωs[i]).AvoidsViewB a →
        (vs[i]'(by omega)).AvoidsView a ∧
          (Env.consAnonList (vs.take i).reverse Ωs[i + 1]).AvoidsViewB a)
    (hΩ : Ω.AvoidsViewB a) :
    (∀ j (hj : j < vs.length), vs[j].AvoidsView a) ∧
      (Ωs[ops.length]'(by omega)).AvoidsViewB a := by
  have key : ∀ i (hi : i ≤ ops.length), (∀ j (hj : j < i), (vs[j]'(by omega)).AvoidsView a) ∧
      (Ωs[i]'(by omega)).AvoidsViewB a := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨fun j hj => absurd hj (Nat.not_lt_zero _), by rw [h0]; exact hΩ⟩
    | succ i ihi =>
        intro hi
        obtain ⟨hvs, hΩi⟩ := ihi (by omega)
        have hin : (Env.consAnonList (vs.take i).reverse (Ωs[i]'(by omega))).AvoidsViewB a := by
          refine Env.AvoidsViewB.consAnonList.mpr ⟨fun v hv => ?_, hΩi⟩
          rw [List.mem_reverse] at hv
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
          rw [List.getElem_take]
          exact hvs j (by simp only [List.length_take] at hj; omega)
        obtain ⟨h1, h2⟩ := ih i (by omega) hin
        refine ⟨fun j hj => ?_, (Env.AvoidsViewB.consAnonList.mp h2).2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hvs j hj
        · exact h1
  exact ⟨fun j hj => (key ops.length le_rfl).1 j (by omega), (key ops.length le_rfl).2⟩

/-- **Operand evaluation creates no mutable borrow** (round m39, w3): from an environment
    avoiding the view `a`, the evaluated value and the resulting environment avoid it. -/
theorem EvalOp.avoidsView {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a : Lifetime}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value} (h : EvalOp D Δ Γ Ω op v Ω')
    (hΩ : Ω.AvoidsViewB a) : v.AvoidsView a ∧ Ω'.AvoidsViewB a := by
  induction h with
  | move _ hp _ _ hw =>
      obtain ⟨ρ, hr⟩ := hp.envRead
      exact ⟨hΩ.envRead hr, hΩ.write (Value.AvoidsView.leaf (by simp)
        fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt]) hw⟩
  | copy _ hp hc hΩ' =>
      subst hΩ'
      obtain ⟨ρ, hr⟩ := hp.envRead
      exact ⟨hc.avoidsView (hΩ.envRead hr), hΩ⟩
  | lit _ hv hΩ' =>
      subst hv hΩ'
      exact ⟨Value.AvoidsView.leaf (by simp)
        fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt], hΩ⟩
  | literalValue _ hv hΩ' =>
      subst hv hΩ'
      exact ⟨Value.AvoidsView.leaf (by simp)
        fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt], hΩ⟩
  | @tuple Ω₀ _ v₀ Ω₁ ops vs Ωs _ hv henvs h0 hlast hvalues _ ih =>
      obtain ⟨hvs, hΩ₁⟩ := EvalOp.avoidsView_seq henvs h0 hvalues ih hΩ
      subst hv
      refine ⟨Value.AvoidsView.of_children (by simp) fun e c hc => ?_,
        by rw [← hlast]; exact hΩ₁⟩
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact hvs i hi
      | _ => simp [Value.childAt] at hc
  | cons _ hv henvs h0 _ _ _ _ _ _ _ hvalues _ hlast ih =>
      obtain ⟨hvs, hΩ₁⟩ := EvalOp.avoidsView_seq henvs h0.symm hvalues ih hΩ
      subst hv
      refine ⟨Value.AvoidsView.of_children (by simp) fun e c hc => ?_,
        by rw [← hlast]; exact hΩ₁⟩
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact hvs i hi
      | _ => simp [Value.childAt] at hc

/-! ### Fix C of `reports/bc3-wC-m300.md` (round m304A): lifetimes fresh at a call

A callee body tracks at depth `0` (the caller's frames) only the caller's lifetimes that are fresh
at the call (`Env.FreshAtCall_m304A`): no hard head carries them, no mutable borrow has them as
view, and no folded node of a named binding names them in its header. The last clause is new: at
crate KV (`reports/bc3-wC-m300.md`) a caller lifetime `'x` named only by a fold header (a pending
RightForget site `mut_loan 'x σ`) was tracked, and a walk of the callee realizing that site writes
`VML('x, …)` whose cover need not exist. The one consumer of the depth-0 carry (`CallPtr`, the
set `{γ}`, `γ` fresh) is unaffected: `γ` is fresh at the call in this sense. -/

/-- Proof-only (round m304A): **no folded node of `v` names `a` in its header** (its lifetime
    arguments and its type arguments). -/
def Value.AvoidsHdr_m304A (a : Lifetime) (v : Value) : Prop :=
  ∀ (P : PathElems) (T : String) (n : Nat) (c : Bool) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    Read v P (.adt T n c (some (αs, θ₀)) τs vs ηs ζ φ) →
      some a ∉ αs ∧ ∀ τ ∈ τs, a ∉ τ.lifetimes

/-- A value valid in a context where `a` is dead names `a` in no header. -/
theorem Value.AvoidsHdr_m304A.of_allValid {Ξ : BC.LftCtx} {a : Lifetime} {v : Value}
    (h : v.AllValidLifetimes Ξ) (ha : ¬ BC.LftLive Ξ a) : v.AvoidsHdr_m304A a := by
  intro P T n c αs θ₀ τs vs ηs ζ φ hr
  obtain ⟨hαs, hτs, -⟩ := Value.AllValidLifetimes.read h hr
  refine ⟨fun hm => ?_, fun τ hτ hm => ha (BC.Ty.lifetimes_allLive (hτs τ hτ) a hm)⟩
  rcases hαs (some a) hm with h0 | h1
  · cases h0
  · exact ha h1

/-- A write of a value naming `a` in no header into such a value. -/
theorem Value.AvoidsHdr_m304A.write {a : Lifetime} {v new out : Value} {P : PathElems}
    (h : v.AvoidsHdr_m304A a) (hnew : new.AvoidsHdr_m304A a) (hw : Write v P new out) :
    out.AvoidsHdr_m304A a := by
  intro R T n c αs θ₀ τs vs ηs ζ φ hr
  rcases hw.read_cases hr with ⟨-, hs⟩ | ⟨S, -, hs⟩ | ⟨S, -, hne, old, hold, hwo⟩
  · exact h R T n c αs θ₀ τs vs ηs ζ φ hs
  · exact hnew S T n c αs θ₀ τs vs ηs ζ φ hs
  · have hinv : ∃ vs₀, old = .adt T n c (some (αs, θ₀)) τs vs₀ ηs ζ φ := by
      cases hwo with
      | base hp _ => exact absurd hp hne
      | fieldAdt hv _ _ hout _ =>
          subst hv
          injection hout with h₁ h₂ h₃ h₄ h₅ _ h₇ h₈ h₉
          subst h₁ h₂ h₃ h₄ h₅ h₇ h₈ h₉
          exact ⟨_, rfl⟩
      | _ => simp_all
    obtain ⟨vs₀, rfl⟩ := hinv
    exact h R T n c αs θ₀ τs vs₀ ηs ζ φ hold

/-- A node with no child that is not a folded value names nothing in a header. -/
theorem Value.AvoidsHdr_m304A.leaf {a : Lifetime} {v : Value}
    (hhead : ∀ T n c hd τs vs ηs ζ φ, v ≠ .adt T n c hd τs vs ηs ζ φ)
    (hleaf : ∀ e, v.childAt e = none) : v.AvoidsHdr_m304A a := by
  intro P T n c αs θ₀ τs vs ηs ζ φ hr
  cases P with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact absurd rfl (hhead T n c _ τs vs ηs ζ φ)
  | cons e P =>
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hr
      rw [hleaf e] at hd
      cases hd

/-- Proof-only (round m304A): **no folded node of a named binding of `Ω` names `a` in its
    header.** -/
def Env.AvoidsHdr_m304A (a : Lifetime) (Ω : Env) : Prop :=
  ∀ (x : String) (v : Value), (BC.Binder.named x, v) ∈ Ω.bindings → v.AvoidsHdr_m304A a

theorem Env.AvoidsHdr_m304A.write {a : Lifetime} {Ω Ω' : Env} {π : Path} {new : Value}
    (h : Ω.AvoidsHdr_m304A a) (hnew : new.AvoidsHdr_m304A a) (hw : EnvWrite Ω π new Ω') :
    Ω'.AvoidsHdr_m304A a := by
  intro x v hb
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
  obtain ⟨b₀, r, out, hr, hout, hwr⟩ := hw.binding_cases
  by_cases hip : i = π.pos
  · subst hip
    rw [hout] at hi
    cases hi
    exact (h x r (List.mem_of_getElem? hr)).write hnew hwr
  · rw [hw.bindings_getElem?_ne hip] at hi
    exact h x v (List.mem_of_getElem? hi)

/-- Anonymous bindings are not read by `Env.AvoidsHdr_m304A`. -/
theorem Env.AvoidsHdr_m304A.consAnonList {a : Lifetime} {vs : List Value} {Ω : Env} :
    (Env.consAnonList vs Ω).AvoidsHdr_m304A a ↔ Ω.AvoidsHdr_m304A a := by
  simp only [Env.AvoidsHdr_m304A, Env.bindings_consAnonList, List.mem_append, List.mem_map]
  constructor
  · intro h x v hb
    exact h x v (.inr hb)
  · intro h x v hb
    rcases hb with ⟨w, -, hw⟩ | hb
    · cases hw
    · exact h x v hb

/-- A valid environment names a lifetime dead in its context in no header. -/
theorem Env.AvoidsHdr_m304A.of_allValid {Ξ : BC.LftCtx} {a : Lifetime} {Ω : Env}
    (h : ∀ b ∈ Ω.bindings, b.2.AllValidLifetimes Ξ) (ha : ¬ BC.LftLive Ξ a) :
    Ω.AvoidsHdr_m304A a :=
  fun _ _ hb => Value.AvoidsHdr_m304A.of_allValid (h _ hb) ha

/-- **Operand evaluation writes no header** (round m304A): it only moves values out, writing a
    `⊥` leaf; the held components of a tuple or constructor are anonymous bindings. -/
theorem EvalOp.avoidsHdr_m304A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a : Lifetime}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value} (h : EvalOp D Δ Γ Ω op v Ω')
    (hΩ : Ω.AvoidsHdr_m304A a) : Ω'.AvoidsHdr_m304A a := by
  induction h with
  | move _ _ _ _ hw =>
      exact hΩ.write (Value.AvoidsHdr_m304A.leaf (by simp)
        fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt]) hw
  | copy _ _ _ hΩ' =>
      subst hΩ'
      exact hΩ
  | lit _ _ hΩ' =>
      subst hΩ'
      exact hΩ
  | literalValue _ _ hΩ' =>
      subst hΩ'
      exact hΩ
  | @tuple Ω₀ _ v₀ Ω₁ ops vs Ωs _ _ henvs h0 hlast _ _ ih =>
      have key : ∀ i (hi : i ≤ ops.length), (Ωs[i]'(by omega)).AvoidsHdr_m304A a := by
        intro i
        induction i with
        | zero => exact fun _ => by rw [h0]; exact hΩ
        | succ i ihi =>
            intro hi
            exact Env.AvoidsHdr_m304A.consAnonList.mp
              (ih i (by omega) (Env.AvoidsHdr_m304A.consAnonList.mpr (ihi (by omega))))
      rw [← hlast]
      exact key ops.length le_rfl
  | @cons Ω₀ _ v₀ Ω₁ _ _ _ ops υs Ωs _ _ _ _ henvs h0 _ _ _ _ _ _ _ _ _ hlast ih =>
      have key : ∀ i (hi : i ≤ ops.length), (Ωs[i]'(by omega)).AvoidsHdr_m304A a := by
        intro i
        induction i with
        | zero => exact fun _ => by rw [← h0]; exact hΩ
        | succ i ihi =>
            intro hi
            exact Env.AvoidsHdr_m304A.consAnonList.mp
              (ih i (by omega) (Env.AvoidsHdr_m304A.consAnonList.mpr (ihi (by omega))))
      rw [← hlast]
      exact key ops.length le_rfl

/-- Proof-only (round m304A, fix C of `reports/bc3-wC-m300.md`): **`a` is fresh at a call made from
    `Ω`**: no hard head of `Ω` carries it (`Env.AvoidsHard`), no mutable borrow of `Ω` has it as
    view (`Env.AvoidsViewB`), and no folded node of a named binding of `Ω` names it in its header
    (`Env.AvoidsHdr_m304A`). The callee body tracks at depth `0` exactly the caller's live,
    non-frozen lifetimes fresh at the call (`Φ_b 0`, `Call/ExecutionStep.lean`). -/
def Env.FreshAtCall_m304A (a : Lifetime) (Ω : Env) : Prop :=
  Ω.AvoidsHard a ∧ Ω.AvoidsViewB a ∧ Ω.AvoidsHdr_m304A a

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

/-- A named binding of the frames below the current one lies outside the current frame. -/
theorem Env.exists_pos_of_mem_outFrames {Ω : Env} {b : Binder × Value}
    (hmem : b ∈ Ω.outFrames.bindings) :
    ∃ i, Ω.curFrame.bindings.length ≤ i ∧ Ω.bindings[i]? = some b := by
  rw [Env.outFrames_bindings] at hmem
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  refine ⟨Ω.curFrame.bindings.length + j, Nat.le_add_right _ _, ?_⟩
  rw [Env.bindings_eq_curFrame_append, List.getElem?_append_right (Nat.le_add_right _ _)]
  simpa using hj

/-- **The caller kill-steps at a named binding of the frames below**: the container kill-steps,
    for tracked lifetimes neither hidden nor frozen. -/
theorem Env.CallerKillSteps.containerKillSteps {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω : Env} (h : Env.CallerKillSteps D Δ G F Θ Ω)
    (hX' : ∀ a ∈ F, a ∉ Ω.hidden) (hfz : ∀ a ∈ F, a ∉ G.frozen)
    {x : String} {root : Value} (hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings) :
    root.ContainerKillSteps D Δ Θ F := by
  intro Q₀ e R y c ℓ α₀ α τ_p_0 τ_p w hvis hy hct hyc hr hF
  obtain ⟨i, hi, hget⟩ := Env.exists_pos_of_mem_outFrames hmem
  have hlook : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hread : EnvRead Ω ⟨i, Q₀ ++ e :: R⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base hlook (hy.append (Read.cons_iff.mpr ⟨c, hyc, hr⟩))
  have hnv : ¬ Ω.VisiblePath ⟨i, Q₀ ++ e :: R⟩ := by
    rintro ⟨x', v, hget', hvis'⟩
    rw [hget] at hget'
    cases hget'
    obtain ⟨c', hc'⟩ := Value.VisibleAlong.visibleChildAt_of_read' hvis' hy
    rw [hct.visibleChildAt] at hc'
    cases hc'
  have hnin : ¬ Ω.InsideFoldedHiding ⟨i, Q₀ ++ e :: R⟩ α₀ := by
    rintro ⟨π_f, e', S, Tau, n, αs, τs, υs, ηs, ζ, φ, -, -, hrf, hη⟩
    exact hX' α₀ hF (hrf.hidden_subset α₀ (by simp [Value.hidden, hη]))
  obtain ⟨h₁, h₂⟩ := h _ ℓ α₀ α τ_p_0 τ_p w hread hnv hi hF (hfz α₀ hF) (.inr hnin)
  cases α with
  | none => exact HasType.mono (BC.Ctx.Le.kill_self _ _) (h₁ (.inl rfl))
  | some a => exact h₂ (by simp)

/-- **The carried covers at a named binding of the frames below.** -/
theorem Env.RevealPayload.revealedCoveredF {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} (h : Env.RevealPayload D Δ G F Ω) {x : String}
    {root : Value} (hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings) :
    root.RevealedCoveredF D Δ G F :=
  fun Q₀ e R y c u => h x root Q₀ e R y c u hmem

/-- **The arguments keep a lifetime avoided**: evaluating the arguments of a call in sequence, the
    evaluated ones held, keeps `Env.AvoidsHard`. -/
theorem EvalOp.chain_avoidsHard {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {a : Lifetime} {ops : List BC.Operand} {Ωs : Nat → Env} {υs : Nat → Value} (h0 : Ωs 0 = Ω)
    (hchain : ∀ k < ops.length, ∀ op_k, ops[k]? = some op_k →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)) op_k (υs k)
        (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1))))
    (hΩ : Ω.AvoidsHard a) :
    ∀ k ≤ ops.length, (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)).AvoidsHard a := by
  intro k
  induction k with
  | zero =>
      intro _
      simpa [Env.consAnonList, h0] using hΩ
  | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      obtain ⟨hv, hΩ'⟩ := EvalOp.avoidsHard (hchain k (by omega) ops[k]
        (List.getElem?_eq_getElem (by omega))) hprev
      obtain ⟨hheld, hrest⟩ := Env.AvoidsHard.consAnonList.mp hΩ'
      refine Env.AvoidsHard.consAnonList.mpr ⟨fun v hm => ?_, hrest⟩
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact hv
      · exact hheld v hm

/-- **The arguments keep a view avoided** (round m39, w3): twin of `EvalOp.chain_avoidsHard`. -/
theorem EvalOp.chain_avoidsView {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {a : Lifetime} {ops : List BC.Operand} {Ωs : Nat → Env} {υs : Nat → Value} (h0 : Ωs 0 = Ω)
    (hchain : ∀ k < ops.length, ∀ op_k, ops[k]? = some op_k →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)) op_k (υs k)
        (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1))))
    (hΩ : Ω.AvoidsViewB a) :
    ∀ k ≤ ops.length, (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)).AvoidsViewB a := by
  intro k
  induction k with
  | zero =>
      intro _
      simpa [Env.consAnonList, h0] using hΩ
  | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      obtain ⟨hv, hΩ'⟩ := EvalOp.avoidsView (hchain k (by omega) ops[k]
        (List.getElem?_eq_getElem (by omega))) hprev
      obtain ⟨hheld, hrest⟩ := Env.AvoidsViewB.consAnonList.mp hΩ'
      refine Env.AvoidsViewB.consAnonList.mpr ⟨fun v hm => ?_, hrest⟩
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact hv
      · exact hheld v hm

/-- Proof-only (round m37, w3; AvoidsView of `reports/bc3-w3-m36.md`): **no mutable borrow of `Ω`
    has view `a`**. -/
def Env.AvoidsView (a : Lifetime) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    ¬ EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)

theorem Env.AvoidsViewB.toView {a : Lifetime} {Ω : Env} (h : Ω.AvoidsViewB a) :
    Env.AvoidsView a Ω :=
  fun _ ℓ α₀ τ_p_0 τ_p w hr => h.envRead hr [] _ (.base rfl rfl) ℓ α₀ τ_p_0 τ_p w rfl

/-- Proof-only: the container facts, at a named binding `u` of the caller's frame after a call made
    in the context `Γ` from `Ω` (reaching `Ω'`), of every set of the caller's live lifetimes that
    no hard head of `Ω` carries and no mutable borrow of `Ω` has as view (round m39, w3: the
    AvoidsView premise of `reports/bc3-w3-m36.md`). Round m304A (fix C of
    `reports/bc3-wC-m300.md`): for the sets of lifetimes FRESH at the call
    (`Env.FreshAtCall_m304A`: also named by no fold header of a named binding of `Ω`), the only
    sets the one consumer (`CallPtr`, `F = {γ}`, `γ` fresh) instantiates. -/
def CallerFreshFacts (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (Γ' : BC.LftCtx) (Ω' : Env) (u : Value) : Prop :=
  ∀ F : Finset Lifetime, F ⊆ Γ.live → Disjoint F Γ.frozen →
    (∀ a ∈ F, Env.FreshAtCall_m304A a Ω) → u.FreshCovered D Δ (Env.hctx Γ' Ω') F

end BorrowCheck.LLBCA.Call

end
