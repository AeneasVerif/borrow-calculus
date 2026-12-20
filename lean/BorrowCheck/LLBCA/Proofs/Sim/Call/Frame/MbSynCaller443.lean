module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerFresh
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19LiveKS401
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteLandingKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeepBot

/-!
# The caller's own frame off the folded spine across a call (round m443A)

`reports/bc3-wA-m443.md`. The per-depth syntactic carry of a callee body (`Env.SynCarry_m372B`,
now from depth `1` on) carries `outer_mb_syn` at any frozen set `G` below the caller's live set,
in particular in the CALLER's own frame (depth `1` of the body). Read at a named binding of the
caller's frame after the call, it is the per-binding fact `Call.CallerMbSyn_m443A`: a mutable
borrow whose initial lifetime is neither in `G` nor reached from `G` is off the binding's folded
spine or inside a folded value hiding its initial lifetime's chain. Its entry needs the lifetimes
of the caller's live set outside `G` to be no initial lifetime of a mutable borrow of the caller's
environment (`Env.AvoidsInitB_m443A`, kept by the evaluation of the arguments) and to start no
anchor pair. At Eval-CallPtr, `G = Γ.live` (the caller's live set without the fresh `γ`): the
new subjects of the call-return `End {γ}` (initial lifetime reached from `γ` only) are not at a
pinnable position at the End's entry.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### No mutable borrow with a given initial lifetime -/

/-- Proof-only (round m443A): no mutable borrow of `v` has the initial lifetime `a`. -/
def Value.AvoidsInit_m443A (a : Lifetime) (v : Value) : Prop :=
  ∀ P c, Read v P c → ∀ ℓ α τ_p_0 τ_p w, c ≠ .mutBorrow ℓ a α τ_p_0 τ_p w

theorem Value.AvoidsInit_m443A.read {a : Lifetime} {v c : Value} {P : PathElems}
    (h : v.AvoidsInit_m443A a) (hr : Read v P c) : c.AvoidsInit_m443A a :=
  fun Q d hd => h (P ++ Q) d (hr.append hd)

theorem Value.AvoidsInit_m443A.of_children {a : Lifetime} {v : Value}
    (hhead : ∀ ℓ α τ_p_0 τ_p w, v ≠ .mutBorrow ℓ a α τ_p_0 τ_p w)
    (hch : ∀ e c, v.childAt e = some c → c.AvoidsInit_m443A a) : v.AvoidsInit_m443A a := by
  intro P c hr
  cases P with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact hhead
  | cons e P =>
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      exact hch e d hd P c hdr

theorem Value.AvoidsInit_m443A.write {a : Lifetime} {v new out : Value} {P : PathElems}
    (h : v.AvoidsInit_m443A a) (hnew : new.AvoidsInit_m443A a) (hw : Write v P new out) :
    out.AvoidsInit_m443A a := by
  intro R r hr
  rcases hw.read_cases hr with ⟨-, hs⟩ | ⟨S, -, hs⟩ | ⟨S, -, hne, old, hold, hwo⟩
  · exact h R r hs
  · exact hnew S r hs
  · obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hne
    intro ℓ α τ_p_0 τ_p w he
    subst he
    obtain ⟨w₀, rfl, -⟩ := hwo.cons_inv_mutBorrow
    exact h R _ hold ℓ α τ_p_0 τ_p w₀ rfl

private theorem Value.AvoidsInit_m443A.leaf {a : Lifetime} {v : Value}
    (hhead : ∀ ℓ α τ_p_0 τ_p w, v ≠ .mutBorrow ℓ a α τ_p_0 τ_p w)
    (hleaf : ∀ e, v.childAt e = none) : v.AvoidsInit_m443A a :=
  Value.AvoidsInit_m443A.of_children hhead fun e c hc => by rw [hleaf e] at hc; cases hc

private theorem Value.AvoidsInit_m443A.child {a : Lifetime} {v c : Value} {e : PathElem}
    (h : v.AvoidsInit_m443A a) (hc : v.childAt e = some c) : c.AvoidsInit_m443A a :=
  h.read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

/-- A copy creates no mutable borrow. -/
theorem Copy.avoidsInit_m443A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a : Lifetime}
    {v v' : Value} (h : Copy D Δ Γ v v') (hv : v.AvoidsInit_m443A a) : v'.AvoidsInit_m443A a := by
  induction h with
  | var hv₀ hv' _ _ ih =>
      subst hv₀ hv'
      refine Value.AvoidsInit_m443A.of_children (by simp) fun e c hc => ?_
      cases e with
      | var =>
          simp [Value.childAt] at hc
          subst hc
          exact ih (hv.child (e := .var) rfl)
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | lit _ hv' | literalValue _ hv' | shrBorrow _ hv' | symbolicElim _ hv' | fnPtr _ hv' =>
      subst hv'
      exact Value.AvoidsInit_m443A.leaf (by simp)
        fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt]
  | tuple hv₀ hv' hlen _ ih =>
      subst hv₀ hv'
      refine Value.AvoidsInit_m443A.of_children (by simp) fun e c hc => ?_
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
      refine Value.AvoidsInit_m443A.of_children (by simp) fun e c hc => ?_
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
      refine Value.AvoidsInit_m443A.of_children (by simp) fun e c hc => ?_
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
      refine ih (Value.AvoidsInit_m443A.of_children (by simp) fun e c hc => ?_)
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
      refine Value.AvoidsInit_m443A.of_children (by simp) fun e c hc => ?_
      cases e with
      | ifThenElse =>
          simp [Value.childAt] at hc
          subst hc
          exact ih (hv.child (e := .ifThenElse) rfl)
      | deref | loan | cycle | bot | var | field => simp [Value.childAt] at hc

/-- Proof-only (round m443A): every binding of `Ω` avoids the initial lifetime `a`. -/
def Env.AvoidsInitB_m443A (a : Lifetime) (Ω : Env) : Prop :=
  ∀ b ∈ Ω.bindings, b.2.AvoidsInit_m443A a

theorem Env.AvoidsInitB_m443A.write {a : Lifetime} {Ω Ω' : Env} {π : Path} {new : Value}
    (h : Ω.AvoidsInitB_m443A a) (hnew : new.AvoidsInit_m443A a) (hw : EnvWrite Ω π new Ω') :
    Ω'.AvoidsInitB_m443A a := by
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

theorem Env.AvoidsInitB_m443A.envRead {a : Lifetime} {Ω : Env} {π : Path} {v : Value}
    (h : Ω.AvoidsInitB_m443A a) (hr : EnvRead Ω π v) : v.AvoidsInit_m443A a := by
  cases hr with
  | base hl hrd =>
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
      exact (h b (List.mem_of_getElem? hb)).read hrd

theorem Env.AvoidsInitB_m443A.consAnonList {a : Lifetime} {vs : List Value} {Ω : Env} :
    (Env.consAnonList vs Ω).AvoidsInitB_m443A a ↔
      (∀ v ∈ vs, v.AvoidsInit_m443A a) ∧ Ω.AvoidsInitB_m443A a := by
  simp only [Env.AvoidsInitB_m443A, Env.bindings_consAnonList, List.mem_append, List.mem_map]
  constructor
  · intro h
    exact ⟨fun v hv => h _ (.inl ⟨v, hv, rfl⟩), fun b hb => h b (.inr hb)⟩
  · rintro ⟨h₁, h₂⟩ b (⟨v, hv, rfl⟩ | hb)
    · exact h₁ v hv
    · exact h₂ b hb

/-- A valid environment avoids every initial lifetime dead in its context. -/
theorem Env.AvoidsInitB_m443A.of_allValid {Ξ : BC.LftCtx} {a : Lifetime} {Ω : Env}
    (h : ∀ b ∈ Ω.bindings, b.2.AllValidLifetimes Ξ) (ha : ¬ BC.LftLive Ξ a) :
    Ω.AvoidsInitB_m443A a := by
  intro b hb P c hr ℓ α τ_p_0 τ_p w he
  subst he
  exact ha (Value.AllValidLifetimes.read (h b hb) hr).1

theorem EvalOp.avoidsInit_seq_m443A {a : Lifetime} {Ω : Env} {ops : List BC.Operand}
    {vs : List Value} {Ωs : List Env} (henvs : Ωs.length = ops.length + 1) (h0 : Ωs[0] = Ω)
    (hvalues : vs.length = ops.length)
    (ih : ∀ (i : Nat) (hi : i < ops.length),
      (Env.consAnonList (vs.take i).reverse Ωs[i]).AvoidsInitB_m443A a →
        (vs[i]'(by omega)).AvoidsInit_m443A a ∧
          (Env.consAnonList (vs.take i).reverse Ωs[i + 1]).AvoidsInitB_m443A a)
    (hΩ : Ω.AvoidsInitB_m443A a) :
    (∀ j (hj : j < vs.length), vs[j].AvoidsInit_m443A a) ∧
      (Ωs[ops.length]'(by omega)).AvoidsInitB_m443A a := by
  have key : ∀ i (hi : i ≤ ops.length), (∀ j (hj : j < i), (vs[j]'(by omega)).AvoidsInit_m443A a) ∧
      (Ωs[i]'(by omega)).AvoidsInitB_m443A a := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨fun j hj => absurd hj (Nat.not_lt_zero _), by rw [h0]; exact hΩ⟩
    | succ i ihi =>
        intro hi
        obtain ⟨hvs, hΩi⟩ := ihi (by omega)
        have hin : (Env.consAnonList (vs.take i).reverse (Ωs[i]'(by omega))).AvoidsInitB_m443A a := by
          refine Env.AvoidsInitB_m443A.consAnonList.mpr ⟨fun v hv => ?_, hΩi⟩
          rw [List.mem_reverse] at hv
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
          rw [List.getElem_take]
          exact hvs j (by simp only [List.length_take] at hj; omega)
        obtain ⟨h1, h2⟩ := ih i (by omega) hin
        refine ⟨fun j hj => ?_, (Env.AvoidsInitB_m443A.consAnonList.mp h2).2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hvs j hj
        · exact h1
  exact ⟨fun j hj => (key ops.length le_rfl).1 j (by omega), (key ops.length le_rfl).2⟩

/-- **Operand evaluation creates no mutable borrow** (round m443A, the initial-lifetime twin of
    `EvalOp.avoidsView`). -/
theorem EvalOp.avoidsInit_m443A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {a : Lifetime}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value} (h : EvalOp D Δ Γ Ω op v Ω')
    (hΩ : Ω.AvoidsInitB_m443A a) : v.AvoidsInit_m443A a ∧ Ω'.AvoidsInitB_m443A a := by
  induction h with
  | move _ hp _ _ hw =>
      obtain ⟨ρ, hr⟩ := hp.envRead
      exact ⟨hΩ.envRead hr, hΩ.write (Value.AvoidsInit_m443A.leaf (by simp)
        fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt]) hw⟩
  | copy _ hp hc hΩ' =>
      subst hΩ'
      obtain ⟨ρ, hr⟩ := hp.envRead
      exact ⟨hc.avoidsInit_m443A (hΩ.envRead hr), hΩ⟩
  | lit _ hv hΩ' =>
      subst hv hΩ'
      exact ⟨Value.AvoidsInit_m443A.leaf (by simp)
        fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt], hΩ⟩
  | literalValue _ hv hΩ' =>
      subst hv hΩ'
      exact ⟨Value.AvoidsInit_m443A.leaf (by simp)
        fun e => by cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt], hΩ⟩
  | @tuple Ω₀ _ v₀ Ω₁ ops vs Ωs _ hv henvs h0 hlast hvalues _ ih =>
      obtain ⟨hvs, hΩ₁⟩ := EvalOp.avoidsInit_seq_m443A henvs h0 hvalues ih hΩ
      subst hv
      refine ⟨Value.AvoidsInit_m443A.of_children (by simp) fun e c hc => ?_,
        by rw [← hlast]; exact hΩ₁⟩
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact hvs i hi
      | _ => simp [Value.childAt] at hc
  | cons _ hv henvs h0 _ _ _ _ _ _ _ hvalues _ hlast ih =>
      obtain ⟨hvs, hΩ₁⟩ := EvalOp.avoidsInit_seq_m443A henvs h0.symm hvalues ih hΩ
      subst hv
      refine ⟨Value.AvoidsInit_m443A.of_children (by simp) fun e c hc => ?_,
        by rw [← hlast]; exact hΩ₁⟩
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact hvs i hi
      | _ => simp [Value.childAt] at hc

/-- **The arguments keep an initial lifetime avoided** (twin of `EvalOp.chain_avoidsView`). -/
theorem EvalOp.chain_avoidsInit_m443A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {a : Lifetime} {ops : List BC.Operand} {Ωs : Nat → Env} {υs : Nat → Value} (h0 : Ωs 0 = Ω)
    (hchain : ∀ k < ops.length, ∀ op_k, ops[k]? = some op_k →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)) op_k (υs k)
        (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1))))
    (hΩ : Ω.AvoidsInitB_m443A a) :
    ∀ k ≤ ops.length,
      (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)).AvoidsInitB_m443A a := by
  intro k
  induction k with
  | zero =>
      intro _
      simpa [Env.consAnonList, h0] using hΩ
  | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      obtain ⟨hv, hΩ'⟩ := EvalOp.avoidsInit_m443A (hchain k (by omega) ops[k]
        (List.getElem?_eq_getElem (by omega))) hprev
      obtain ⟨hheld, hrest⟩ := Env.AvoidsInitB_m443A.consAnonList.mp hΩ'
      refine Env.AvoidsInitB_m443A.consAnonList.mpr ⟨fun v hm => ?_, hrest⟩
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact hv
      · exact hheld v hm


/-! ### The folded spine across `Value.eraseTypes` and `Value.strictView` -/

/-- One step of the folded spine: a spine head (`Value.pinSpineHead`) with a child there. -/
theorem Value.foldedSpineAlong_single_iff_m443A (v : Value) (e : PathElem) :
    v.FoldedSpineAlong [e] ↔ v.pinSpineHead = true ∧ (v.childAt e).isSome := by
  cases v with
  | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box
  | adt | bot | fnPtr | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong, Value.pinSpineHead, Value.childAt,
            List.getElem?_eq_some_iff]
  | resLoan res =>
      cases res with
      | true | false =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong, Value.pinSpineHead, Value.childAt]

/-- `Value.eraseTypes` keeps the spine heads. -/
theorem Value.pinSpineHead_eraseTypes_m443A (v : Value) :
    v.eraseTypes.pinSpineHead = v.pinSpineHead := by
  cases v with
  | lit | var | tuple | variants | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | box | fnPtr | ifThenElse => rfl
  | deadMutBorrow _ _ _ _ _ o => cases o with | none | some => rfl
  | deadShrBorrow _ _ _ o => cases o with | none | some => rfl
  | bot o => cases o with | none | some => rfl
  | adt _ _ cons => cases cons with | false | true => rfl

/-- `Value.strictView` keeps the spine head of a node that is not a hidden shared loan with no
    view. -/
theorem Value.pinSpineHead_strictView_m443A (v : Value)
    (hv : ∀ ℓ u, v ≠ .shrLoan false ℓ none u) : v.strictView.pinSpineHead = v.pinSpineHead := by
  cases v with
  | lit | var | tuple | variants | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | box | fnPtr | ifThenElse | adt => simp [Value.strictView, Value.pinSpineHead]
  | deadMutBorrow _ _ _ _ _ o => cases o with | none | some => simp [Value.strictView, Value.pinSpineHead]
  | deadShrBorrow _ _ _ o => cases o with | none | some => simp [Value.strictView, Value.pinSpineHead]
  | bot o => cases o with | none | some => simp [Value.strictView, Value.pinSpineHead]
  | shrLoan vis ℓ α u =>
      cases vis with
      | true => simp [Value.strictView, Value.pinSpineHead]
      | false =>
          cases α with
          | none => exact absurd rfl (hv ℓ u)
          | some a => simp [Value.strictView, Value.pinSpineHead]

/-- **The folded spine back across `Value.eraseTypes`**: two values with the same erasure have the
    same folded spines (one direction; the relation is symmetric). -/
theorem Value.foldedSpineAlong_of_eraseTypes_m443A : ∀ {P : PathElems} {v v' : Value},
    v.eraseTypes = v'.eraseTypes → v'.FoldedSpineAlong P → v.FoldedSpineAlong P
  | [], _, _, _, _ => trivial
  | e :: P, v, v', h, hs => by
      obtain ⟨hs1, c', hc', hsc'⟩ := Value.foldedSpineAlong_cons_iff.mp hs
      obtain ⟨c, hc, hcc⟩ := Value.eraseTypes_childAt h hc'
      refine Value.foldedSpineAlong_cons_iff.mpr ⟨?_, c, hc, ?_⟩
      · obtain ⟨hh, -⟩ := (Value.foldedSpineAlong_single_iff_m443A v' e).mp hs1
        refine (Value.foldedSpineAlong_single_iff_m443A v e).mpr ⟨?_, by rw [hc]; rfl⟩
        rw [← Value.pinSpineHead_eraseTypes_m443A v, h, Value.pinSpineHead_eraseTypes_m443A]
        exact hh
      · exact Value.foldedSpineAlong_of_eraseTypes_m443A hcc hsc'

open MbOrigin InvisibleBorrowsAt in
/-- **A mutable borrow of a strict view, back in the value** (`Value.strictView_mutBorrow_hiding`
    with the folded spine): same signature, its folded ancestors hiding a lifetime kept, and a
    folded-spine path in the strict view comes from a folded-spine path. -/
theorem Value.strictView_mbSpine_m443A {v : Value} {P : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (h : Read v.strictView P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    ∃ Q w, Read v Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      (v.strictView.FoldedSpineAlong P → v.FoldedSpineAlong Q) ∧
      ∀ b, v.InsideFoldedHidingAlong Q b → v.strictView.InsideFoldedHidingAlong P b := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v P with
  | h n ih =>
      subst hsize
      by_cases hsl : ∃ ℓ' u, v = .shrLoan false ℓ' none u
      · obtain ⟨ℓ', u, rfl⟩ := hsl
        have hu : Read u.strictView P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
          simpa only [Value.strictView] using h
        obtain ⟨Q, w, hr, hsp, hH⟩ := ih (sizeOf u) (by simp) hu rfl
        refine ⟨.loan :: Q, w, Read.cons_iff.mpr ⟨u, rfl, hr⟩, fun hs => ?_, fun b hb => ?_⟩
        · have hs' : u.strictView.FoldedSpineAlong P := by simpa only [Value.strictView] using hs
          exact hsp hs'
        · simp only [Value.strictView]
          rcases (hiding_cons (c := u) rfl).mp hb with ⟨_, _, _, _, _, _, _, _, he, -⟩ | hb
          · cases he
          · exact hH b hb
      · have hv : ∀ ℓ' u, v ≠ .shrLoan false ℓ' none u := fun ℓ' u he => hsl ⟨ℓ', u, he⟩
        obtain ⟨f, hf, hch, -⟩ := Value.strictView_children v hv
        have hfold : ∀ b, FoldedHiding v b → FoldedHiding v.strictView b := by
          rintro b ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl, hb⟩
          exact ⟨T, n, αs, τs, Values.strictView υs, ηs, ζ, φ, by simp only [Value.strictView], hb⟩
        have hhead : ∀ {e : PathElem} {c : Value}, v.childAt e = some c →
            v.strictView.FoldedSpineAlong [e] → v.FoldedSpineAlong [e] := by
          intro e c hc hs
          obtain ⟨hh, -⟩ := (Value.foldedSpineAlong_single_iff_m443A _ e).mp hs
          refine (Value.foldedSpineAlong_single_iff_m443A v e).mpr ⟨?_, by rw [hc]; rfl⟩
          rw [← Value.pinSpineHead_strictView_m443A v hv]
          exact hh
        cases P with
        | nil =>
            have he := h.det (.base rfl rfl)
            have hnil : ∀ b, ¬ Value.InsideFoldedHidingAlong v [] b := by
              rintro b ⟨Q, e, S, _, _, _, _, _, _, _, _, hP, -⟩
              simp at hP
            cases v with
            | mutBorrow ℓ₁ a₁ b₁ p₁ q₁ c =>
                simp only [Value.strictView, Value.mutBorrow.injEq] at he
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
                exact ⟨[], c, .base rfl rfl, fun _ => trivial, fun b hb => absurd hb (hnil b)⟩
            | shrLoan vis ℓ₁ a u =>
                cases vis with
                | true => simp [Value.strictView] at he
                | false =>
                    cases a with
                    | none => exact absurd rfl (hv ℓ₁ u)
                    | some a => simp [Value.strictView] at he
            | bot o τ =>
                cases o with
                | none => simp [Value.strictView] at he
                | some u => simp [Value.strictView] at he
            | deadMutBorrow a p₀ p c₀ c o =>
                cases o with
                | none => simp [Value.strictView] at he
                | some u => simp [Value.strictView] at he
            | deadShrBorrow a τ₀ τ o =>
                cases o with
                | none => simp [Value.strictView] at he
                | some u => simp [Value.strictView] at he
            | lit | var | tuple | variants | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
            | virtualMutLoan | fakeMutLoan | shrBorrow | resBorrow | activatedResBorrow
            | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr
            | ifThenElse => simp [Value.strictView] at he
        | cons e P =>
            obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp h
            have hc'' := hc'
            rw [hch e] at hc'
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hc'
            have hlt := Value.sizeOf_childAt hc
            rcases hf c with hfc | hfc
            · rw [hfc] at hr
              obtain ⟨Q, w, hrQ, hsp, hH⟩ := ih (sizeOf c) hlt hr rfl
              refine ⟨e :: Q, w, Read.cons_iff.mpr ⟨c, hc, hrQ⟩, fun hs => ?_, fun b hb => ?_⟩
              · obtain ⟨hs1, d, hd, hsd⟩ := Value.foldedSpineAlong_cons_iff.mp hs
                rw [hc''] at hd
                obtain rfl := Option.some.inj hd
                rw [hfc] at hsd
                exact Value.foldedSpineAlong_cons_iff.mpr ⟨hhead hc hs1, c, hc, hsp hsd⟩
              · rcases (hiding_cons hc).mp hb with hb | hb
                · exact (hiding_cons hc'').mpr (.inl (hfold b hb))
                · exact (hiding_cons hc'').mpr (.inr (by rw [hfc]; exact hH b hb))
            · rw [hfc] at hr
              refine ⟨e :: P, w', Read.cons_iff.mpr ⟨c, hc, hr⟩, fun hs => ?_, fun b hb => ?_⟩
              · obtain ⟨hs1, d, hd, hsd⟩ := Value.foldedSpineAlong_cons_iff.mp hs
                rw [hc''] at hd
                obtain rfl := Option.some.inj hd
                rw [hfc] at hsd
                exact Value.foldedSpineAlong_cons_iff.mpr ⟨hhead hc hs1, c, hc, hsd⟩
              · rcases (hiding_cons hc).mp hb with hb | hb
                · exact (hiding_cons hc'').mpr (.inl (hfold b hb))
                · exact (hiding_cons hc'').mpr (.inr (by rw [hfc]; exact hb))

/-! ### The value-level clause and the per-binding fact of a call -/

/-- A fold of `root` on `P` hiding `α₀` or a member of its chain in `E`, as a lifetime it hides. -/
theorem Value.insideFoldedHidingChainAlong_iff_m443A {E : Env} {root : Value} {P : PathElems}
    {α₀ : Lifetime} :
    root.InsideFoldedHidingChainAlong E P α₀ ↔
      ∃ b, (b = α₀ ∨ b ∈ Env.chain E α₀) ∧ root.InsideFoldedHidingAlong P b := by
  constructor
  · rintro ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη | ⟨η, hη, hc⟩⟩
    · exact ⟨α₀, .inl rfl, Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
    · exact ⟨η, .inr hc, Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
  · rintro ⟨b, rfl | hc, Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
    · exact ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, .inl hη⟩
    · exact ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, .inr ⟨b, hη, hc⟩⟩

/-- Proof-only (round m443A): **`outer_mb_syn` at one binding** — a mutable borrow of `u` whose
    initial lifetime or view passes the gate `g` is off `u`'s folded spine or inside a folded
    value of `u` hiding its lifetime or a lifetime of its anchor chain in `E`. -/
def Value.MbSynV_m443A (g : Lifetime → Prop) (E : Env) (u : Value) : Prop :=
  ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Read u P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (g α₀ → ¬ u.FoldedSpineAlong P ∨ u.InsideFoldedHidingChainAlong E P α₀) ∧
    (∀ a, α = some a → g a → ¬ u.FoldedSpineAlong P ∨ u.InsideFoldedHidingChainAlong E P a)

/-- A smaller gate and growing chains keep the clause. -/
theorem Value.MbSynV_m443A.mono {g g' : Lifetime → Prop} {E E' : Env} {u : Value}
    (h : u.MbSynV_m443A g E) (hg : ∀ a, g' a → g a)
    (hC : ∀ a, Env.chain E a ⊆ Env.chain E' a) : u.MbSynV_m443A g' E' := by
  intro P ℓ α₀ α τ_p_0 τ_p w hr
  have h0 := h P ℓ α₀ α τ_p_0 τ_p w hr
  refine ⟨fun hg' => (h0.1 (hg α₀ hg')).imp id fun hi => ?_,
    fun a ha hg' => (h0.2 a ha (hg a hg')).imp id fun hi => ?_⟩
  · obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη | ⟨η, hη, hc⟩⟩ := hi
    · exact ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, .inl hη⟩
    · exact ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, .inr ⟨η, hη, hC α₀ hc⟩⟩
  · obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη | ⟨η, hη, hc⟩⟩ := hi
    · exact ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, .inl hη⟩
    · exact ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, .inr ⟨η, hη, hC a hc⟩⟩

/-- **A change of the environment** keeping the anchor pairs and keeping hidden the lifetimes
    hidden in `u` (the chains of the folds of `u` only grow), with a smaller gate. -/
theorem Value.MbSynV_m443A.env {g g' : Lifetime → Prop} {E E' : Env} {u : Value}
    (h : u.MbSynV_m443A g E) (hg : ∀ a, g' a → g a)
    (hanc : ∀ p ∈ E.anchors, p ∈ E'.anchors) (hrh : ∀ η ∈ u.hidden, η ∈ E'.hidden) :
    u.MbSynV_m443A g' E' := by
  intro P ℓ α₀ α τ_p_0 τ_p w hr
  have h0 := h P ℓ α₀ α τ_p_0 τ_p w hr
  refine ⟨fun hg' => (h0.1 (hg α₀ hg')).imp id fun hi => ?_,
    fun a ha hg' => (h0.2 a ha (hg a hg')).imp id fun hi => ?_⟩
  · obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη | ⟨η, hη, hc⟩⟩ := hi
    · exact ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, .inl hη⟩
    · exact ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, .inr ⟨η, hη,
        Env.mem_chain_of_anchors hanc hc (hrh η (hrQ.hidden_subset η (by simp [Value.hidden, hη])))⟩⟩
  · obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη | ⟨η, hη, hc⟩⟩ := hi
    · exact ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, .inl hη⟩
    · exact ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, .inr ⟨η, hη,
        Env.mem_chain_of_anchors hanc hc (hrh η (hrQ.hidden_subset η (by simp [Value.hidden, hη])))⟩⟩

/-- **Across a change of the stored types** (`Value.eraseTypes`, the caller's layout restore). -/
theorem Value.MbSynV_m443A.of_eraseTypes {g : Lifetime → Prop} {E : Env} {r w : Value}
    (h : r.MbSynV_m443A g E) (he : w.eraseTypes = r.eraseTypes) : w.MbSynV_m443A g E := by
  intro P ℓ α₀ α τ_p_0 τ_p x hr
  obtain ⟨c, hc, hcc⟩ := Value.rel_read_back (Rel := fun v v' => v.eraseTypes = v'.eraseTypes)
    (fun hrel hc' => Value.eraseTypes_childAt hrel hc') he.symm hr
  simp only [Value.eraseTypes] at hcc
  obtain ⟨p₀', p', c', rfl, -⟩ := Value.eraseTypes_eq_mutBorrow_m227A hcc
  have h0 := h P ℓ α₀ α p₀' p' c' hc
  have htr : ∀ {b}, ¬ r.FoldedSpineAlong P ∨ r.InsideFoldedHidingChainAlong E P b →
      ¬ w.FoldedSpineAlong P ∨ w.InsideFoldedHidingChainAlong E P b := by
    intro b hrb
    rcases hrb with hns | hi
    · exact .inl fun hs => hns (Value.foldedSpineAlong_of_eraseTypes_m443A he.symm hs)
    · refine .inr ?_
      obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩ := hi
      obtain ⟨s, hs, hss⟩ := Value.rel_read_fwd (Rel := fun v v' => v.eraseTypes = v'.eraseTypes)
        (fun hrel hc' => Value.eraseTypes_childAt hrel.symm hc' |>.imp fun _ h' => ⟨h'.1, h'.2.symm⟩)
        he.symm hrQ
      simp only [Value.eraseTypes] at hss
      obtain ⟨τs', vs, rfl, -, -⟩ := Value.eraseTypes_eq_adt_m227A hss.symm
      exact ⟨Q, e, S, T, n, αs, τs', vs, ηs, ζ, φ, hP, hs, hη⟩
  exact ⟨fun hg => htr (h0.1 hg), fun a ha hg => htr (h0.2 a ha hg)⟩

open InvisibleBorrowsAt in
/-- **Across `Value.strictView`** (the caller's layout restore). -/
theorem Value.MbSynV_m443A.strictView {g : Lifetime → Prop} {E : Env} {w : Value}
    (h : w.MbSynV_m443A g E) : w.strictView.MbSynV_m443A g E := by
  intro P ℓ α₀ α τ_p_0 τ_p x hr
  obtain ⟨Q, y, hrQ, hsp, hH⟩ := Value.strictView_mbSpine_m443A hr
  have h0 := h Q ℓ α₀ α τ_p_0 τ_p y hrQ
  have htr : ∀ {b}, ¬ w.FoldedSpineAlong Q ∨ w.InsideFoldedHidingChainAlong E Q b →
      ¬ w.strictView.FoldedSpineAlong P ∨ w.strictView.InsideFoldedHidingChainAlong E P b := by
    intro b hwb
    rcases hwb with hns | hi
    · exact .inl fun hs => hns (hsp hs)
    · obtain ⟨b', hb', hfb⟩ := Value.insideFoldedHidingChainAlong_iff_m443A.mp hi
      exact .inr (Value.insideFoldedHidingChainAlong_iff_m443A.mpr ⟨b', hb', hH b' hfb⟩)
  exact ⟨fun hg => htr (h0.1 hg), fun a ha hg => htr (h0.2 a ha hg)⟩

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

/-- Proof-only (round m443A, `reports/bc3-wA-m443.md`): **the caller's own frame off the folded
    spine after a call** — at a named binding `u` of the caller's frame after a call made in `Γ`
    from `Ω` (reaching `Ω'`), for every set `G` of the caller's live lifetimes containing
    `Γ.frozen` such that the rest `Γ.live \ G` is neither the initial lifetime nor the view of
    any mutable borrow of `Ω` and starts no anchor pair of `Ω`: a mutable borrow of `u` whose
    initial lifetime or view is neither in `G` nor reached from `G` in `Ω'` is off `u`'s folded
    spine or inside a folded value hiding its chain in `Ω'`. Read by Eval-CallPtr at `G = Γ.live`
    (the CallPtr's `γ` is the rest): the new subjects of the `End {γ}` sit at no pinnable
    position at the End's entry. -/
def CallerMbSyn_m443A (Γ : BC.LftCtx) (Ω Ω' : Env) (u : Value) : Prop :=
  ∀ G : Finset Lifetime, G ⊆ Γ.live → Γ.frozen ⊆ G →
    (∀ a ∈ Γ.live \ G, Ω.AvoidsInitB_m443A a) →
    (∀ a ∈ Γ.live \ G, Ω.AvoidsViewB a) →
    (∀ p ∈ Ω.anchors, p.1 ∉ Γ.live \ G) →
    u.MbSynV_m443A (fun a => a ∉ G ∧ a ∉ Ω'.reach G) Ω'

end BorrowCheck.LLBCA.Call

end
