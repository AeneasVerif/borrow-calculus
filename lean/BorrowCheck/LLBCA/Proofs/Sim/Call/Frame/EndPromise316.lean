module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndPromiseKit316
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndLand285
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.UnexposedKill270

/-!
# The promise half at the start of the post-phase walk (round m316A, EL-3)

Round EL-3 of `reports/bc3-wI-m285.md`: the promise half of the End kit (`Env.PromiseLandedOuter`
at the End exit) is, after the proved member reduction `Env.PromiseLandedOuter.of_members_m270I`,
the no-member residue `Env.PromiseLandedOuterNM_m270I`, i.e. TCP-S
(`Env.TrackedCrossPromise`) at the FIXED family `(H₀, Γ.frozen)`, `H₀` the hidden lifetimes at the
End's entry (m285I cp. 5). This file re-parametrizes the parked TCP-S thread
(`Env.TrackedCrossPromise.endPhase_iiik_m55A`, aimed at `(Γ.live, Γ.frozen)`, which the member
fact makes vacuous) to that family and carries it across the ending of the hard shared borrows,
the checked End run, the metadata End and the dead-hidden cleanup, to the START of the post-phase
walk.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Entry and exit conversions (m285I cp. 5, port) -/

/-- **Entry** (m285I, port m316A): the stored promise clause gives TCP-S at the family tracking the
    entry's hidden lifetimes against the frozen set (the hidden-subject part of
    `Env.PromiseSubject`; content gate `a ∉ Γ.frozen`). -/
theorem Env.PromiseLandedOuter.toTcpHid_m285I {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.PromiseLandedOuter D Γ Ω) :
    Env.TrackedCrossPromise D (fun _ => Ω.hidden.toFinset) (fun _ => Γ.frozen) Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w X a ho hb hr htr hexp hl ha
  obtain ⟨i, hi, hle⟩ := Env.outer_index_kst k hb ho
  refine h i x root π.projs ℓ α₀ α τ_p_0 τ_p w X a hi hr hle (.inl ?_) hexp hl (.inr ha)
  rcases htr with ⟨h₀, -⟩ | ⟨b, rfl, h₀, -⟩
  · exact .inl (List.mem_toFinset.mp h₀)
  · exact .inr ⟨b, rfl, List.mem_toFinset.mp h₀⟩

/-- **Exit** (m285I, port m316A): TCP-S at `(H₀, Γ.frozen)` gives the no-member residue of
    `promise_landed` at any later state whose hidden lifetimes are among `H₀` and not frozen. -/
theorem Env.PromiseLandedOuterNM_m270I.of_tcpHid_m285I {Γ : BC.LftCtx} {H₀ : Finset Lifetime}
    {Ω : Env} (h : Env.TrackedCrossPromise D (fun _ => H₀) (fun _ => Γ.frozen) Ω)
    (hsub : ∀ a, a ∈ Ω.hidden → a ∈ H₀) (hhf : ∀ a, a ∈ Ω.hidden → a ∉ Γ.frozen) :
    Env.PromiseLandedOuterNM_m270I D Γ Ω := by
  intro i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr hi hhid _ _ hexp hl ha
  refine h 0 ⟨i, S⟩ x root ℓ α₀ α τ_p_0 τ_p w X a (by simpa [Env.OutsideCurFrame] using hi)
    (by simpa using hb) hr ?_ hexp hl ?_
  · rcases hhid with h₀ | ⟨b, rfl, h₀⟩
    · exact .inl ⟨hsub _ h₀, hhf _ h₀⟩
    · exact .inr ⟨b, rfl, hsub _ h₀, hhf _ h₀⟩
  · rcases ha with ha | ha
    · exact hhf _ ha
    · exact ha

/-- **The promise half from TCP-S and the member fact** (m285I, port m316A): composition with the
    proved `Env.PromiseLandedOuter.of_members_m270I`. -/
theorem Env.PromiseLandedOuter.of_tcpHid_m285I {Γ : BC.LftCtx} {H₀ : Finset Lifetime} {Ω : Env}
    (h : Env.TrackedCrossPromise D (fun _ => H₀) (fun _ => Γ.frozen) Ω)
    (hmem : Env.MembersUnexposed_m210C D Γ Ω) (hlh : ∀ c ∈ Γ.live, c ∉ Ω.hidden)
    (hsub : ∀ a, a ∈ Ω.hidden → a ∈ H₀) (hhf : ∀ a, a ∈ Ω.hidden → a ∉ Γ.frozen) :
    Env.PromiseLandedOuter D Γ Ω :=
  Env.PromiseLandedOuter.of_members_m270I hmem hlh
    (Env.PromiseLandedOuterNM_m270I.of_tcpHid_m285I h hsub hhf)

/-! ### Small facts about the End rules' nodes -/

/-- Reads are functional at an environment path. -/
theorem EnvRead.det_m316A {Ω : Env} {π : Path} {u v : Value} (h : EnvRead Ω π u)
    (h' : EnvRead Ω π v) : u = v := by
  cases h with
  | base hl hr =>
      cases h' with
      | base hl' hr' =>
          rw [hl] at hl'
          cases hl'
          exact Read.det hr hr'

/-- A reserved loan is a landing subject of its initial lifetime (hard when live, soft
    otherwise). -/
theorem Value.resLoan_subj_m316A {res : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Ty} {v_c : Value} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} :
    (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).LandSubjectAt [] α₀ := by
  cases res with
  | true => exact .inl (.inr ⟨_, _, _, _, _, _, _, _, _, _, .base rfl rfl, .inl rfl⟩)
  | false => exact .inr (.inl ⟨_, _, _, _, _, _, _, _, _, .base rfl rfl⟩)

/-- An activated reserved borrow is no landing subject. -/
theorem Value.not_landSubject_arb_m316A {α : Option Lifetime} {τ_p : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {a : Lifetime} :
    ¬ (Value.activatedResBorrow α τ_p β τ_f c).LandSubjectAt [] a := by
  rintro (((⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩) | ⟨_, _, _, _, _, _, _, _, _, _, hr, -⟩) | hs)
  · cases Read.det hr (.base rfl rfl)
  · cases Read.det hr (.base rfl rfl)
  · cases Read.det hr (.base rfl rfl)
  · obtain ⟨m, hm, hms⟩ := Value.softLoanAt_iff.mp hs
    obtain rfl := Read.det hm (.base rfl rfl)
    exact hms

/-- Below an activated reserved borrow, every path is in its activated content. -/
theorem Value.arb_inArl_m316A {α : Option Lifetime} {τ_p : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {c y : Value} {Z : PathElems}
    (hZ : Read (Value.activatedResBorrow α τ_p β τ_f c) Z y) (hne : Z ≠ []) :
    (Value.activatedResBorrow α τ_p β τ_f c).InArlArbContent Z := by
  cases Z with
  | nil => exact absurd rfl hne
  | cons e T =>
      obtain ⟨c', hc, -⟩ := Read.cons_iff.mp hZ
      cases e with
      | loan => exact ⟨[], T, _, rfl, .base rfl rfl, .inl ⟨_, _, _, _, _, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- The arrival of an activated reserved borrow: its landing subjects are in its activated
    content. -/
theorem Value.arb_subjInArl_m316A {α : Option Lifetime} {τ_p : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {c : Value} :
    ∀ (Z : PathElems) (y : Value) (a : Lifetime),
      Read (Value.activatedResBorrow α τ_p β τ_f c) Z y → y.LandSubjectAt [] a →
      (Value.activatedResBorrow α τ_p β τ_f c).InArlArbContent Z := by
  intro Z y a hZ hy
  refine Value.arb_inArl_m316A hZ fun hne => ?_
  subst hne
  obtain rfl := Read.det hZ (.base rfl rfl)
  exact Value.not_landSubject_arb_m316A hy

/-- The arrival of an activated reserved borrow: its soft slots are in its activated content. -/
theorem Value.arb_softInArl_m316A {α : Option Lifetime} {τ_p : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {c : Value} :
    ∀ (Z : PathElems) (m : Value),
      Read (Value.activatedResBorrow α τ_p β τ_f c) Z m → m.SoftSlotC_m210C →
      (Value.activatedResBorrow α τ_p β τ_f c).InArlArbContent Z := by
  intro Z m hZ hm
  refine Value.arb_inArl_m316A hZ fun hne => ?_
  subst hne
  obtain rfl := Read.det hZ (.base rfl rfl)
  exact Value.not_softC_m284A rfl hm

/-- A mutable loan is a leaf. -/
theorem Value.mutLoan_leaf_m316A {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} (e : PathElem) : (Value.mutLoan vis ℓ β₀ β τ_f τs).childAt e = none := by
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => rfl

/-- A mutable loan's landing subject is its initial lifetime, which a cyclic reserved loan of the
    same trigger lifetime also has. -/
theorem Value.mutLoan_subj_crl_m316A {vis vis' : Bool} {ℓ ℓ' : LoanId} {Α_c : BC.LftSet}
    {β₀ β β' : Lifetime} {τ_f τ_f' : BC.Ty} {τs τs' : List BC.Ty} {v_c : Value} (a : Lifetime)
    (h : (Value.mutLoan vis ℓ β₀ β τ_f τs).LandSubjectAt [] a) :
    (Value.cyclicResLoan vis' ℓ' Α_c β₀ β' τ_f' τs' v_c).LandSubjectAt [] a := by
  rcases h with ((⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩) | ⟨_, _, _, _, _, _, _, _, _, _, hr, -⟩) |
      hs
  · cases Read.det hr (.base rfl rfl)
    exact .inr (.inr ⟨_, _, _, _, _, _, _, .base rfl rfl⟩)
  · cases Read.det hr (.base rfl rfl)
  · cases Read.det hr (.base rfl rfl)
  · obtain ⟨m, hm, hms⟩ := Value.softLoanAt_iff.mp hs
    obtain rfl := Read.det hm (.base rfl rfl)
    exact hms.elim

/-- **TCP-S (fixed-environment form) across the write of a leaf at a subject of the same
    lifetime** (environment form of `Value.TCPBack_m55A.leafSubj_m316A`). -/
theorem Env.TrackedCrossPromiseIn_m55A.envWrite_leafSubj_m316A {L Φ : Nat → Finset Lifetime}
    {Ω Ω' E : Env} {π : Path} {x n : Value} (h : Env.TrackedCrossPromiseIn_m55A D L Φ Ω E)
    (hw : EnvWrite Ω π x Ω') (hr : EnvRead Ω π n) (hxL : ∀ e, x.childAt e = none)
    (hxH : ¬ x.HoldsLiveRes) (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hsub : ∀ a, x.LandSubjectAt [] a → n.LandSubjectAt [] a) :
    Env.TrackedCrossPromiseIn_m55A D L Φ Ω' E := by
  cases hw with
  | @base root out hl hwr hΩ =>
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root at hroot
      subst hroot hΩ
      have hrn : Read root₀ π.projs n := by
        cases hr with
        | base hl' hr' =>
            rw [hl] at hl'
            cases hl'
            exact hr'
      exact h.update_outer (N := fun _ => False) hget
        (fun _ _ _ _ => Value.TCPBack_m55A.leafSubj_m316A hwr hrn hxL hxH hxM hsub)
        (fun _ _ hf => hf.elim) fun _ _ hc => hc

/-- `Env.TrackedCrossPromiseIn_m55A.arrive_m316A` with the slot's chain-free landing. -/
theorem Env.TrackedCrossPromiseIn_m55A.arriveP_m316A {L Φ : Nat → Finset Lifetime}
    {Ω Ω' E : Env} {π_l : Path} {x n : Value}
    (h : Env.TrackedCrossPromiseIn_m55A D L Φ Ω E) (hw : EnvWrite Ω π_l x Ω')
    (hr : EnvRead Ω π_l n)
    (hslot : ∀ k xn root, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
      Ω.bindings[π_l.pos]? = some (.named xn, root) →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w₀ : Value) (Y : PathElems), π_l.projs = S ++ .deref :: Y →
        Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) → Env.TrackedAtD L Φ k α₀ α →
        root.ExposedMB D S → Value.PromiseLandedFree_m316A D w₀ τ_p Y)
    (hprom : Env.PromSafeAt_m333B D L Φ Ω π_l x)
    (harr : ∀ k xn root out, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
      Ω.bindings[π_l.pos]? = some (.named xn, root) → Write root π_l.projs x out →
      ∀ (Z : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value), Read x Z (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ out.ExposedMB D (π_l.projs ++ Z)) :
    Env.TrackedCrossPromiseIn_m55A D L Φ Ω' E :=
  h.arrive_m316A hw hr
    (fun k xn root hk hb S ℓ α₀ α τ_p_0 τ_p w₀ Y hY hm htr hx =>
      .inl (hslot k xn root hk hb S ℓ α₀ α τ_p_0 τ_p w₀ Y hY hm htr hx)) hprom harr

/-- `Env.SoftPromC_m316A.arrive_m316A` with the slot's chain-free landing. -/
theorem Env.SoftPromC_m316A.arriveP_m316A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π_l : Path} {x n : Value}
    (h : Env.SoftPromC_m316A D L Φ Ω) (hw : EnvWrite Ω π_l x Ω') (hr : EnvRead Ω π_l n)
    (hslot : ∀ k xn root, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
      Ω.bindings[π_l.pos]? = some (.named xn, root) →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w₀ : Value) (Y : PathElems), π_l.projs = S ++ .deref :: Y →
        Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) → Env.TrackedAtD L Φ k α₀ α →
        root.ExposedMB D S → Value.PromiseLandedFree_m316A D w₀ τ_p Y)
    (hprom : Env.PromSafeAt_m333B D L Φ Ω π_l x)
    (harr : ∀ k xn root out, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
      Ω.bindings[π_l.pos]? = some (.named xn, root) → Write root π_l.projs x out →
      ∀ (Z : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value), Read x Z (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ out.ExposedMB D (π_l.projs ++ Z)) :
    Env.SoftPromC_m316A D L Φ Ω' :=
  h.arrive_m316A hw hr
    (fun k xn root hk hb S ℓ α₀ α τ_p_0 τ_p w₀ Y hY hm htr hx =>
      .inl (hslot k xn root hk hb S ℓ α₀ α τ_p_0 τ_p w₀ Y hY hm htr hx)) hprom harr

/-! ### The soft-slot promise fact across the End run's steps that are not give-backs -/

/-- **Across the ending of the hard shared borrows** (kills of shared borrows). -/
theorem Env.SoftPromC_m316A.shrEnvEnd_m316A {L Φ : Nat → Finset Lifetime} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.SoftPromC_m316A D L Φ Ω) (hs : ShrEnvEnd Γ Ω Ω') :
    Env.SoftPromC_m316A D L Φ Ω' := by
  induction hs with
  | refl => exact h
  | tail _ hst ih =>
      cases hst with
      | kill _ _ hw =>
          exact ih.envWrite_kill_m316A hw
            (fun e hs => by
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong] at hs)
            (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ h => absurd h (Value.not_softC_m284A rfl))

/-- **Across `ReorgEnd-EnlargeCyclicSets`**: the cyclic nodes are rewritten in place (a cyclic
    mutable loan or cyclic reserved borrow by one of the same kind). -/
theorem Env.SoftPromC_m316A.enlargeCyclicSets_m316A {L Φ : Nat → Finset Lifetime} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.SoftPromC_m316A D L Φ Ω) (hE : EnlargeCyclicSets Γ Ω Ω') :
    Env.SoftPromC_m316A D L Φ Ω' := by
  induction hE with
  | refl => exact h
  | tail _ hs ih =>
      cases hs with
      | mutable hb hl _ _ hw₁ hw₂ =>
          have hl₁ := EnvWrite.enlargeMut_loan_read hb hl hw₁
          refine (ih.envWrite_kill_m316A hw₁ (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
            (fun _ _ _ _ _ _ h => by cases h)
            (fun _ _ h => absurd h (Value.not_softC_m284A rfl))).envWrite_kill_m316A hw₂
            (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
            (fun _ _ _ _ _ _ h => by cases h) fun u hu _ => ?_
          obtain rfl := EnvRead.det_m316A hu hl₁
          exact .inl ⟨_, _, _, _, _, _, rfl⟩
      | reserved hl hb _ _ hw₁ hw₂ =>
          have hb₁ := EnvWrite.enlargeRes_borrow_read hl hb hw₁
          refine (ih.envWrite_inert_m316A hl hw₁
            (fun e => by
              cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => exact Iff.rfl)
            Value.inert_cyclicResLoan_tuD Value.inert_cyclicResLoan_tuD
            (fun h => absurd h (Value.not_softC_m284A rfl))).envWrite_kill_m316A hw₂
            (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
            (fun _ _ _ _ _ _ h => by cases h) fun u hu _ => ?_
          obtain rfl := EnvRead.det_m316A hu hb₁
          exact .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)

/-- **The soft-slot promise fact across one End-phase step**, given it across the step when it
    is a give-back (`hgb`; the twin of `DirectReorgEnd.tcp_m55A`). -/
theorem DirectReorgEnd.softPromC_m316A {L Φ : Nat → Finset Lifetime} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (hs : DirectReorgEnd D Δ Γ Ω Ω')
    (hgb : DirectReorgEnd.GiveBack D Δ Γ Ω Ω' → Env.SoftPromC_m316A D L Φ Ω →
      Env.SoftPromC_m316A D L Φ Ω')
    (h : Env.SoftPromC_m316A D L Φ Ω) : Env.SoftPromC_m316A D L Φ Ω' := by
  cases hs with
  | deadMutBorrow _ hw =>
      exact h.envWrite_kill_m316A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => absurd h (Value.not_softC_m284A rfl))
  | pinnedMutBorrowReset _ _ hw =>
      exact h.envWrite_kill_m316A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => absurd h (Value.not_softC_m284A rfl))
  | deadShrBorrow _ hw =>
      exact h.envWrite_kill_m316A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => absurd h (Value.not_softC_m284A rfl))
  | shrBorrowKeep _ _ _ hw =>
      exact h.envWrite_kill_m316A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => absurd h (Value.not_softC_m284A rfl))
  | shrBorrowKill _ _ hw =>
      exact h.envWrite_kill_m316A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => absurd h (Value.not_softC_m284A rfl))
  | shrLoan hr _ hw =>
      exact h.envWrite_inert_m316A hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong])
        Value.inert_shrLoan_tuD Value.inert_shrLoan_tuD
        (fun h => absurd h (Value.not_softC_m284A rfl))
  | mutBorrowKeep hr _ _ hw =>
      exact h.envWrite_same_m316A hr hw Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
        Value.anchorHeadEq_mutBorrow_tuD (fun _ _ _ _ _ _ he => by
          cases he
          exact ⟨_, rfl, .inr rfl⟩)
        (fun h => absurd h (Value.not_softC_m284A rfl))
  | mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) h
  | virtualMutLoan h1 h2 h3 h4 h5 h6 h7 =>
      exact hgb (.virtualMutLoan h1 h2 h3 h4 h5 h6 h7) h
  | fakeMutLoan hr _ hw =>
      exact h.envWrite_inert_m316A hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong])
        Value.inert_fakeMutLoan_tuD Value.inert_fakeMutLoan_tuD
        (fun h => absurd h (Value.not_softC_m284A rfl))
  | cyclicMutBorrowKeep _ hw =>
      exact h.envWrite_kill_m316A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => absurd h (Value.not_softC_m284A rfl))
  | cyclicMutLoan hr _ hw =>
      refine h.envWrite_kill_m316A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) fun u hu _ => ?_
      obtain rfl := EnvRead.det_m316A hu hr
      exact .inl ⟨_, _, _, _, _, _, rfl⟩
  | mutBorrowCyclic _ _ _ _ _ hw =>
      exact h.envWrite_kill_m316A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => absurd h (Value.not_softC_m284A rfl))
  | pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) h
  | pinnedMutBorrowCyclic _ _ _ _ _ hw =>
      exact h.envWrite_kill_m316A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => absurd h (Value.not_softC_m284A rfl))
  | cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8) h
  | @resBorrowKeep _ res _ _ _ _ _ _ _ _ _ hr _ _ hw =>
      refine h.envWrite_kill_m316A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) fun u hu hx => ?_
      obtain rfl := EnvRead.det_m316A hu hr
      cases res with
      | false => exact .inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩)
      | true => exact absurd hx (Value.not_softC_m284A rfl)
  | resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact hgb (.resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16) h
  | resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      exact hgb (.resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) h
  | cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8) h
  | cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact hgb (.cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) h
  | cyclicResBorrowKeep hr _ _ hw =>
      refine h.envWrite_kill_m316A hw (fun e hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ h => by cases h) fun u hu _ => ?_
      obtain rfl := EnvRead.det_m316A hu hr
      exact .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)
  | activatedResBorrow hr _ _ hw =>
      obtain ⟨hH, hA⟩ := Value.headEq_activatedResBorrow_tuD
      obtain ⟨hH', hA'⟩ := Value.headEq_activatedResBorrow_tuD
      exact h.envWrite_same_m316A hr hw hH hA hH' hA' (fun _ _ _ _ _ _ he => by cases he)
        (fun h => absurd h (Value.not_softC_m284A rfl))
  | resLoanKeep hr _ _ hw =>
      exact h.envWrite_same_m316A hr hw Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.2.1
        Value.headEq_resLoan_tuD.1 Value.headEq_resLoan_tuD.2.1
        (fun _ _ _ _ _ _ he => by cases he) (fun h => absurd h (Value.not_softC_m284A rfl))
  | activatedResLoan hr _ _ hw =>
      obtain ⟨hH, hA⟩ := Value.headEq_activatedResLoan_tuD
      obtain ⟨hH', hA'⟩ := Value.headEq_activatedResLoan_tuD
      exact h.envWrite_same_m316A hr hw hH hA hH' hA' (fun _ _ _ _ _ _ he => by cases he)
        (fun h => absurd h (Value.not_softC_m284A rfl))
  | enlargeCyclicSets hE => exact h.enlargeCyclicSets_m316A hE

/-! ### The give-backs: TCP-S and the soft-slot promise fact together -/

/-- `Value.MBBuried_m53A.notExposed_m316A` with the write first (so that the buried value is
    known when its burial is elaborated). -/
theorem Write.notExposed_m316A {root out x : Value} {W Z : PathElems}
    (hw : Write root W x out) (hns : x.MBBuried_m53A) {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hZ : Read x Z (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) : ¬ out.ExposedMB D (W ++ Z) :=
  hns.notExposed_m316A hw hZ

/-- **TCP-S across every give-back, from the soft-slot promise fact** (round m316A; replaces the
    parked `Env.P3DParked_m132D.tcpGiveBackSoft_m55A` for the five soft cases): the three hard-slot
    give-backs as in `Env.TrackedCrossPromise.giveBackH_m316A`; the arrivals at a soft slot
    (ReorgEnd-CyclicMutableBorrow at a cyclic mutable loan, ReorgEnd-ReservedBorrow-Activate's
    borrow write at a reserved borrow `res = false`, ReorgEnd-CyclicReservedBorrow's borrow write at
    a cyclic reserved borrow) inherit the slot's chain-free promise landing from
    `Env.SoftPromC_m316A` (the slot is landed chain-free at the root, `Env.SoftSlotsC_m210C`, so an
    arrived borrow is not exposed); the loan writes of the reserved activations
    (ReorgEnd-ReservedBorrow-Activate, -Cyclic) are self-writes at a reserved loan of the dead
    `α₀`, a landing subject, burying their borrows; an activated reserved borrow buries its
    subjects; ReorgEnd-CyclicReservedBorrow's loan write replaces a cyclic reserved loan of `β₀`
    by a mutable loan of `β₀` (`Env.TrackedCrossPromiseIn_m55A.envWrite_leafSubj_m316A`);
    ReorgEnd-CyclicReservedBorrow-MutReturn is an arrival at the cyclic reserved loan of the dead
    `β₀` (`Env.TrackedCrossPromiseIn_m55A.slotWrite` at a soft subject). -/
theorem Env.TrackedCrossPromise.giveBackS_m316A {Δ : TyVarCtx} {G : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {a b : Env} (hg : DirectReorgEnd.GiveBack D Δ G a b)
    (h : Env.TrackedCrossPromise D L Φ a) (hsp : Env.SoftPromC_m316A D L Φ a)
    (hdl : Env.DyingOuterLanded D G a) (hsc : Env.SoftSlotsC_m210C D a)
    (hG : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden) (hΦG : ∀ k, Φ k ⊆ G.live)
    (hC : Env.ChainSubTuD a b) (hds : Env.DyingOuterSafe_m328B D G a)
    (hdp : Env.DyingPromSafe_m333B D L Φ G a) :
    Env.TrackedCrossPromise D L Φ b := by
  have hIn : Env.TrackedCrossPromiseIn_m55A D L Φ a a := h.toIn_m55A
  have hdeadD : ∀ {α₀ : Lifetime}, BC.LftDead G (some α₀) → α₀ ∉ G.live := fun hd => by
    cases hd with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq hn => cases hα_eq; exact hn
  have hΦd : ∀ {α₀ : Lifetime}, BC.LftDead G (some α₀) → ∀ k, α₀ ∉ Φ k :=
    fun hd k hm => hdeadD hd (hΦG k hm)
  have hdS : ∀ {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty} (e : PathElem) (Y : PathElems),
      ¬ (Value.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none).FoldedSpineAlong (e :: Y) := fun e Y hs => by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse =>
      simp [Value.FoldedSpineAlong] at hs
  have hdL : ∀ {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty} (β : Lifetime),
      ¬ (Value.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none).LoanAt [] β :=
    Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ he => by cases he)
  have hhid₁ : ∀ {Ω₁ : Env} {π : Path} {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty}
      {a_s : Lifetime}, EnvWrite a π (.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none) Ω₁ → a_s ∉ a.hidden →
      a_s ∉ Ω₁.hidden := fun hw ha hh => by
    rcases EnvWrite.hidden_mem_m55A hw _ hh with hh | hh
    · exact ha hh
    · simp [Value.hidden] at hh
  cases hg with
  | mutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      have hha := hG _ (hdeadD hdead)
      have hIn₁ := hIn.envWrite_deadEnd hw₁ hdS hdL (fun _ hs => by simp [Value.SoftNode] at hs)
        (fun _ _ _ _ _ _ he => by cases he)
      have hr₂ := (hw₁.read_disjoint hdisj).mpr hl
      exact (hIn₁.arriveP_m316A hw₂ hr₂
        (hIn₁.hslotSubj_m316A hr₂ (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)))
          (hΦd hdead) (hhid₁ hw₁ hha) hha)
        ((hdp.at_m333B hl (hdeadD hdead)).envWrite_m333B hw₁ hdisj hl fun h => h.elim)
        (Env.arrFree_m316A (Env.slot_envWrite_tuD hw₁ hdisj (hdl.slot_tuD hG hl
          (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
          ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hdead).envWrite_m328B hw₁ hdisj hl fun h => h.elim))).toTCP hC
  | pinnedMutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      have hha := hG _ (hdeadD hdead)
      have hIn₁ := hIn.envWrite_deadEnd hw₁ hdS hdL (fun _ hs => by simp [Value.SoftNode] at hs)
        (fun _ _ _ _ _ _ he => by cases he)
      have hr₂ := (hw₁.read_disjoint hdisj).mpr hl
      exact (hIn₁.arriveP_m316A hw₂ hr₂
        (hIn₁.hslotSubj_m316A hr₂ (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)))
          (hΦd hdead) (hhid₁ hw₁ hha) hha)
        ((hdp.at_m333B hl (hdeadD hdead)).envWrite_m333B hw₁ hdisj hl fun h => h.elim)
        (Env.arrFree_m316A (Env.slot_envWrite_tuD hw₁ hdisj (hdl.slot_tuD hG hl
          (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
          ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hdead).envWrite_m328B hw₁ hdisj hl fun h => h.elim))).toTCP hC
  | virtualMutLoan hl hdead _ _ _ _ hw =>
      have hha := hG _ (hdeadD hdead)
      exact (hIn.arriveP_m316A hw hl
        (hIn.hslotSubj_m316A hl (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))) (hΦd hdead) hha
          hha)
        (hdp.at_m333B hl (hdeadD hdead))
        (Env.arrFree_m316A (hdl.slot_tuD hG hl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩)) hdead)
          (hds.slotDead_m328B hl (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))) hdead))).toTCP hC
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      have hIn₁ := hIn.envWrite_deadEnd hw₁ hdS hdL (fun _ hs => by simp [Value.SoftNode] at hs)
        (fun _ _ _ _ _ _ he => by cases he)
      have hs₁ := hsp.envWrite_deadEnd_m316A hw₁ hdS (fun _ _ _ _ _ _ he => by cases he)
        (fun _ _ h => absurd h (Value.not_softC_m284A rfl))
      have hr₂ := (hw₁.read_disjoint hdisj).mpr hl
      exact (hIn₁.arriveP_m316A hw₂ hr₂
        (hs₁.hslotSoft_m316A hr₂ (.inl ⟨_, _, _, _, _, _, rfl⟩))
        ((hdp.at_m333B hl trivial).envWrite_m333B hw₁ hdisj hl fun h => h.elim)
        (Env.arrFree_m316A (Env.slot_envWrite_tuD hw₁ hdisj
          (hsc.slot hl (.inl ⟨_, _, _, _, _, _, rfl⟩))) ((hds.slot_m328B hl trivial).envWrite_m328B hw₁ hdisj hl fun h => h.elim))).toTCP hC
  | resBorrowActivate hl hb hdead hdisj _ _ _ hvb hv'b _ _ hvl hv'l hv''l hw₁ hw₂ =>
      subst hvl hv'l hv''l hv'b
      have hha := hG _ (hdeadD hdead)
      have hsubj := hIn.hslotSubj_m316A hl Value.resLoan_subj_m316A (hΦd hdead) hha hha
      have hIn₁ := hIn.arriveP_m316A hw₁ hl hsubj
        (.of_not_topHolds (Value.not_topHolds_ite_m328B (Value.not_topHolds_m328B (fun h => h) rfl)
            (Value.not_topHolds_ite_m328B (Value.not_topHolds_m328B (fun h => h) rfl)
              (Value.not_topHolds_m328B (fun h => h) rfl))))
        fun _ _ _ _ _ _ hwr _ _ _ _ _ _ _ hZ => Write.notExposed_m316A hwr
          (.ite Value.mbBuried_activatedResLoan_m53A
            (.ite (Value.MBBuried_m53A.fakeMutLoan Value.mbBuried_mutLoan_m95D)
              Value.mbBuried_mutLoan_m95D)) hZ
      have hs₁ := hsp.arriveP_m316A hw₁ hl hsubj
        (.of_not_topHolds (Value.not_topHolds_ite_m328B (Value.not_topHolds_m328B (fun h => h) rfl)
            (Value.not_topHolds_ite_m328B (Value.not_topHolds_m328B (fun h => h) rfl)
              (Value.not_topHolds_m328B (fun h => h) rfl))))
        fun _ _ _ _ _ _ hwr _ _ _ _ _ _ _ hZ => Write.notExposed_m316A hwr
          (.ite Value.mbBuried_activatedResLoan_m53A
            (.ite (Value.MBBuried_m53A.fakeMutLoan Value.mbBuried_mutLoan_m95D)
              Value.mbBuried_mutLoan_m95D)) hZ
      have hr₂ := (hw₁.read_disjoint hdisj).mpr hb
      split at hw₂
      · exact (hIn₁.arrive_m316A hw₂ hr₂
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .inr Value.arb_subjInArl_m316A)
          (.of_not_topHolds (Value.not_topHolds_m328B (fun h => h) rfl))
          fun _ _ _ _ _ _ hwr _ _ _ _ _ _ _ hZ =>
            Value.mbBuried_activatedResBorrow_m210C.notExposed_m316A hwr hZ).toTCP hC
      · rename_i hres
        have hres' := Bool.eq_false_iff.mpr hres
        subst hres'
        exact (hIn₁.arriveP_m316A hw₂ hr₂
          (hs₁.hslotSoft_m316A hr₂ (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩)))
          (.of_not_topHolds (by rw [hvb]; exact Value.not_topHolds_m328B (fun h => h) rfl))
          (Env.arrFree_m316A (Env.slot_envWrite_tuD hw₁ hdisj
            (hsc.slot hb (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩)))
            (Value.not_holds_ite_m284A (fun h => h)
              (Value.not_holds_ite_m284A (fun h => h) (fun h => h))))
            (.of_not_topHolds (by rw [hvb]; exact Value.not_topHolds_m328B (fun h => h) rfl)))).toTCP hC
  | resBorrowCyclic hl _ hdead _ _ _ _ _ hvl hv'l hv''l hw =>
      subst hvl hv'l hv''l
      have hha := hG _ (hdeadD hdead)
      exact (hIn.arriveP_m316A hw hl
        (hIn.hslotSubj_m316A hl Value.resLoan_subj_m316A (hΦd hdead) hha hha)
        (.of_not_topHolds (Value.not_topHolds_ite_m328B (Value.not_topHolds_m328B (fun h => h) rfl)
            (Value.not_topHolds_ite_m328B (Value.not_topHolds_m328B (fun h => h) rfl)
              (Value.not_topHolds_m328B (fun h => h) rfl))))
        fun _ _ _ _ _ _ hwr _ _ _ _ _ _ _ hZ => Write.notExposed_m316A hwr
          (.ite Value.mbBuried_activatedResLoan_m53A
            (.ite (Value.MBBuried_m53A.fakeMutLoan Value.mbBuried_cyclicResLoan_m53A)
              Value.mbBuried_cyclicResLoan_m53A)) hZ).toTCP hC
  | cyclicResBorrow hl hb hdisj _ _ _ hw₁ hw₂ =>
      have hIn₁ := hIn.envWrite_leafSubj_m316A hw₁ hl Value.mutLoan_leaf_m316A (fun h => h)
        (fun _ _ _ _ _ _ he => by cases he) Value.mutLoan_subj_crl_m316A
      have hs₁ := hsp.envWrite_kill_m316A hw₁ (fun e hs => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at hs)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ _ h => absurd h (Value.not_softC_m284A rfl))
      have hr₂ := (hw₁.read_disjoint hdisj).mpr hb
      exact (hIn₁.arriveP_m316A hw₂ hr₂
        (hs₁.hslotSoft_m316A hr₂ (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)))
        (.of_not_topHolds (Value.not_topHolds_m328B (fun h => h) rfl))
        (Env.arrFree_m316A (Env.slot_envWrite_tuD hw₁ hdisj
          (hsc.slot hb (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)))) (.of_not_topHolds (Value.not_topHolds_m328B (fun h => h) rfl)))).toTCP hC
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      have hha := hG _ (hdeadD hβ₀)
      exact (hIn.arriveP_m316A hw hl
        (hIn.hslotSubj_m316A hl (.inr (.inr ⟨_, _, _, _, _, _, _, .base rfl rfl⟩)) (hΦd hβ₀) hha
          hha)
        (hdp.at_m333B hl (hdeadD hβ₀))
        (Env.arrFree_m316A (hdl.softSlot_m130I hG hl rfl hβ₀)
          (hds.slotDead_m328B hl (.inr rfl) hβ₀))).toTCP hC

/-- **The soft-slot promise fact across every give-back** (round m316A): the borrow kills are dead
    ends; the arrivals at a landing subject slot (the dying hard loans, the cyclic reserved loan of
    ReorgEnd-CyclicReservedBorrow-MutReturn) inherit the slot's chain-free promise landing from
    TCP-S (the slot's lifetime is dead, so untracked and unhidden:
    `Env.TrackedCrossPromiseIn_m55A.hslotSubj_m316A`), the arrivals at a soft slot from the fact
    itself, the self-writes at a reserved loan of the dead `α₀` from TCP-S, an activated reserved
    borrow buries its soft slots; an arrived borrow is not exposed (G-SLOT, or buried). -/
theorem Env.SoftPromC_m316A.giveBack_m316A {Δ : TyVarCtx} {G : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {a b : Env} (hg : DirectReorgEnd.GiveBack D Δ G a b)
    (h : Env.TrackedCrossPromise D L Φ a) (hsp : Env.SoftPromC_m316A D L Φ a)
    (hdl : Env.DyingOuterLanded D G a) (hsc : Env.SoftSlotsC_m210C D a)
    (hG : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden) (hΦG : ∀ k, Φ k ⊆ G.live)
    (hds : Env.DyingOuterSafe_m328B D G a) (hdp : Env.DyingPromSafe_m333B D L Φ G a) :
    Env.SoftPromC_m316A D L Φ b := by
  have hIn : Env.TrackedCrossPromiseIn_m55A D L Φ a a := h.toIn_m55A
  have hdeadD : ∀ {α₀ : Lifetime}, BC.LftDead G (some α₀) → α₀ ∉ G.live := fun hd => by
    cases hd with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq hn => cases hα_eq; exact hn
  have hΦd : ∀ {α₀ : Lifetime}, BC.LftDead G (some α₀) → ∀ k, α₀ ∉ Φ k :=
    fun hd k hm => hdeadD hd (hΦG k hm)
  have hdS : ∀ {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty} (e : PathElem) (Y : PathElems),
      ¬ (Value.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none).FoldedSpineAlong (e :: Y) := fun e Y hs => by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse =>
      simp [Value.FoldedSpineAlong] at hs
  have hdL : ∀ {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty} (β : Lifetime),
      ¬ (Value.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none).LoanAt [] β :=
    Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ he => by cases he)
  have hhid₁ : ∀ {Ω₁ : Env} {π : Path} {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty}
      {a_s : Lifetime}, EnvWrite a π (.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none) Ω₁ → a_s ∉ a.hidden →
      a_s ∉ Ω₁.hidden := fun hw ha hh => by
    rcases EnvWrite.hidden_mem_m55A hw _ hh with hh | hh
    · exact ha hh
    · simp [Value.hidden] at hh
  cases hg with
  | mutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      have hha := hG _ (hdeadD hdead)
      have hIn₁ := hIn.envWrite_deadEnd hw₁ hdS hdL (fun _ hs => by simp [Value.SoftNode] at hs)
        (fun _ _ _ _ _ _ he => by cases he)
      have hs₁ := hsp.envWrite_deadEnd_m316A hw₁ hdS (fun _ _ _ _ _ _ he => by cases he)
        (fun _ _ h => absurd h (Value.not_softC_m284A rfl))
      have hr₂ := (hw₁.read_disjoint hdisj).mpr hl
      exact hs₁.arriveP_m316A hw₂ hr₂
        (hIn₁.hslotSubj_m316A hr₂ (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)))
          (hΦd hdead) (hhid₁ hw₁ hha) hha)
        ((hdp.at_m333B hl (hdeadD hdead)).envWrite_m333B hw₁ hdisj hl fun h => h.elim)
        (Env.arrFree_m316A (Env.slot_envWrite_tuD hw₁ hdisj (hdl.slot_tuD hG hl
          (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
          ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hdead).envWrite_m328B hw₁ hdisj hl fun h => h.elim))
  | pinnedMutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      have hha := hG _ (hdeadD hdead)
      have hIn₁ := hIn.envWrite_deadEnd hw₁ hdS hdL (fun _ hs => by simp [Value.SoftNode] at hs)
        (fun _ _ _ _ _ _ he => by cases he)
      have hs₁ := hsp.envWrite_deadEnd_m316A hw₁ hdS (fun _ _ _ _ _ _ he => by cases he)
        (fun _ _ h => absurd h (Value.not_softC_m284A rfl))
      have hr₂ := (hw₁.read_disjoint hdisj).mpr hl
      exact hs₁.arriveP_m316A hw₂ hr₂
        (hIn₁.hslotSubj_m316A hr₂ (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)))
          (hΦd hdead) (hhid₁ hw₁ hha) hha)
        ((hdp.at_m333B hl (hdeadD hdead)).envWrite_m333B hw₁ hdisj hl fun h => h.elim)
        (Env.arrFree_m316A (Env.slot_envWrite_tuD hw₁ hdisj (hdl.slot_tuD hG hl
          (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
          ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hdead).envWrite_m328B hw₁ hdisj hl fun h => h.elim))
  | virtualMutLoan hl hdead _ _ _ _ hw =>
      have hha := hG _ (hdeadD hdead)
      exact hsp.arriveP_m316A hw hl
        (hIn.hslotSubj_m316A hl (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))) (hΦd hdead) hha
          hha)
        (hdp.at_m333B hl (hdeadD hdead))
        (Env.arrFree_m316A (hdl.slot_tuD hG hl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩)) hdead)
          (hds.slotDead_m328B hl (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))) hdead))
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      have hs₁ := hsp.envWrite_deadEnd_m316A hw₁ hdS (fun _ _ _ _ _ _ he => by cases he)
        (fun _ _ h => absurd h (Value.not_softC_m284A rfl))
      have hr₂ := (hw₁.read_disjoint hdisj).mpr hl
      exact hs₁.arriveP_m316A hw₂ hr₂
        (hs₁.hslotSoft_m316A hr₂ (.inl ⟨_, _, _, _, _, _, rfl⟩))
        ((hdp.at_m333B hl trivial).envWrite_m333B hw₁ hdisj hl fun h => h.elim)
        (Env.arrFree_m316A (Env.slot_envWrite_tuD hw₁ hdisj
          (hsc.slot hl (.inl ⟨_, _, _, _, _, _, rfl⟩))) ((hds.slot_m328B hl trivial).envWrite_m328B hw₁ hdisj hl fun h => h.elim))
  | resBorrowActivate hl hb hdead hdisj _ _ _ hvb hv'b _ _ hvl hv'l hv''l hw₁ hw₂ =>
      subst hvl hv'l hv''l hv'b
      have hha := hG _ (hdeadD hdead)
      have hs₁ := hsp.arriveP_m316A hw₁ hl
        (hIn.hslotSubj_m316A hl Value.resLoan_subj_m316A (hΦd hdead) hha hha)
        (.of_not_topHolds (Value.not_topHolds_ite_m328B (Value.not_topHolds_m328B (fun h => h) rfl)
            (Value.not_topHolds_ite_m328B (Value.not_topHolds_m328B (fun h => h) rfl)
              (Value.not_topHolds_m328B (fun h => h) rfl))))
        fun _ _ _ _ _ _ hwr _ _ _ _ _ _ _ hZ => Write.notExposed_m316A hwr
          (.ite Value.mbBuried_activatedResLoan_m53A
            (.ite (Value.MBBuried_m53A.fakeMutLoan Value.mbBuried_mutLoan_m95D)
              Value.mbBuried_mutLoan_m95D)) hZ
      have hr₂ := (hw₁.read_disjoint hdisj).mpr hb
      split at hw₂
      · exact hs₁.arrive_m316A hw₂ hr₂
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .inr Value.arb_softInArl_m316A)
          (.of_not_topHolds (Value.not_topHolds_m328B (fun h => h) rfl))
          fun _ _ _ _ _ _ hwr _ _ _ _ _ _ _ hZ =>
            Value.mbBuried_activatedResBorrow_m210C.notExposed_m316A hwr hZ
      · rename_i hres
        have hres' := Bool.eq_false_iff.mpr hres
        subst hres'
        exact hs₁.arriveP_m316A hw₂ hr₂
          (hs₁.hslotSoft_m316A hr₂ (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩)))
          (.of_not_topHolds (by rw [hvb]; exact Value.not_topHolds_m328B (fun h => h) rfl))
          (Env.arrFree_m316A (Env.slot_envWrite_tuD hw₁ hdisj
            (hsc.slot hb (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩)))
            (Value.not_holds_ite_m284A (fun h => h)
              (Value.not_holds_ite_m284A (fun h => h) (fun h => h))))
            (.of_not_topHolds (by rw [hvb]; exact Value.not_topHolds_m328B (fun h => h) rfl)))
  | resBorrowCyclic hl _ hdead _ _ _ _ _ hvl hv'l hv''l hw =>
      subst hvl hv'l hv''l
      have hha := hG _ (hdeadD hdead)
      exact hsp.arriveP_m316A hw hl
        (hIn.hslotSubj_m316A hl Value.resLoan_subj_m316A (hΦd hdead) hha hha)
        (.of_not_topHolds (Value.not_topHolds_ite_m328B (Value.not_topHolds_m328B (fun h => h) rfl)
            (Value.not_topHolds_ite_m328B (Value.not_topHolds_m328B (fun h => h) rfl)
              (Value.not_topHolds_m328B (fun h => h) rfl))))
        fun _ _ _ _ _ _ hwr _ _ _ _ _ _ _ hZ => Write.notExposed_m316A hwr
          (.ite Value.mbBuried_activatedResLoan_m53A
            (.ite (Value.MBBuried_m53A.fakeMutLoan Value.mbBuried_cyclicResLoan_m53A)
              Value.mbBuried_cyclicResLoan_m53A)) hZ
  | cyclicResBorrow _ hb hdisj _ _ _ hw₁ hw₂ =>
      have hs₁ := hsp.envWrite_kill_m316A hw₁ (fun e hs => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at hs)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ _ h => absurd h (Value.not_softC_m284A rfl))
      have hr₂ := (hw₁.read_disjoint hdisj).mpr hb
      exact hs₁.arriveP_m316A hw₂ hr₂
        (hs₁.hslotSoft_m316A hr₂ (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)))
        (.of_not_topHolds (Value.not_topHolds_m328B (fun h => h) rfl))
        (Env.arrFree_m316A (Env.slot_envWrite_tuD hw₁ hdisj
          (hsc.slot hb (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)))) (.of_not_topHolds (Value.not_topHolds_m328B (fun h => h) rfl)))
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      have hha := hG _ (hdeadD hβ₀)
      exact hsp.arriveP_m316A hw hl
        (hIn.hslotSubj_m316A hl (.inr (.inr ⟨_, _, _, _, _, _, _, .base rfl rfl⟩)) (hΦd hβ₀) hha
          hha)
        (hdp.at_m333B hl (hdeadD hβ₀))
        (Env.arrFree_m316A (hdl.softSlot_m130I hG hl rfl hβ₀) (hds.slotDead_m328B hl (.inr rfl) hβ₀))

/-- **TCP-S and the soft-slot promise fact along the End's checked run** (round m316A), with the
    dying outer loans and the soft slots carried alongside (`ReorgEnd.Checked.dyingSoftC_m284A`),
    for a family `Φ` of live lifetimes (`hΦG`). Round m333B: the arrivals read the promise-slot
    fact at every state of the run (`hP`, `Env.DyingPromSafe_m333B`) instead of the named
    propositions `Env.CoversHolderLink_m316A`, `Env.TcpSlotLive_m316A`. -/
theorem ReorgEnd.Checked.tcpSoft_m316A {Δ : TyVarCtx} {G : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (hc : ReorgEnd.Checked D Δ G Ω Ω')
    (hC : ∀ a b, ReorgEnd.Checked D Δ G Ω a → DirectReorgEnd D Δ G a b →
      Env.ChainSubTuD a b)
    (hΦG : ∀ k, Φ k ⊆ G.live)
    (hds : Env.DyingOuterLanded D G Ω ∧ Env.SoftSlotsC_m210C D Ω)
    (hS : ∀ a, ReorgEnd.Checked D Δ G Ω a → Env.DyingOuterSafe_m328B D G a)
    (hP : ∀ a, ReorgEnd.Checked D Δ G Ω a → Env.DyingPromSafe_m333B D L Φ G a)
    (h : Env.TrackedCrossPromise D L Φ Ω ∧ Env.SoftPromC_m316A D L Φ Ω) :
    Env.TrackedCrossPromise D L Φ Ω' ∧ Env.SoftPromC_m316A D L Φ Ω' := by
  induction hc with
  | refl => exact h
  | @tail a b hprefix hlast ih =>
      have hda := ReorgEnd.Checked.dyingSoftC_m284A hprefix hC hS hds
      obtain ⟨-, -, hs, Γ₀, Alpha, -, hG, -⟩ := hlast
      have hGh : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden := fun α₀ hα hh => hα (by
        rw [hG, Env.hctx_live_mem_iff]
        exact .inr hh)
      exact ⟨hs.tcp_m55A (fun hg hT => hT.giveBackS_m316A hg ih.2 hda.1 hda.2 hGh
          hΦG (hC _ _ hprefix hs) (hS _ hprefix) (hP _ hprefix)) (hC _ _ hprefix hs) ih.1,
        hs.softPromC_m316A (fun hg hsp => hsp.giveBack_m316A hg ih.1 hda.1 hda.2 hGh
          hΦG (hS _ hprefix) (hP _ hprefix)) ih.2⟩

/-! ### The entry -/

/-- **The soft-slot promise fact from off-spine soft slots**: when every soft slot of a named
    binding outside the current frame is off its folded spine, it is off the spine of the content
    of every exposed borrow above it. -/
theorem Env.SoftPromC_m316A.of_offSpine_m316A {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (hoff : ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (m : Value),
      Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
      Read root P m → m.SoftSlotC_m210C → ¬ root.FoldedSpineAlong P) :
    Env.SoftPromC_m316A D L Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w X m ho hb hr _ hx hm hms
  obtain ⟨i, hi, hle⟩ := Env.outer_index_kst k hb ho
  have hrm : Read root (π.projs ++ .deref :: X) m :=
    hr.append (Read.cons_iff.mpr ⟨w, rfl, hm⟩)
  exact .inr (.inl fun hs => hoff i x root _ m hle hi hrm hms
    ((Value.FoldedSpineAlong.append_iff_tuD hr).mpr ⟨hx.1, hs⟩))

/-- **The soft-slot promise fact at a state of the invariant** (round m316A): closed cycles put
    the cyclic mutable loans and cyclic reserved borrows off every folded spine
    (`Env.ClosedCycles.cml_offSpine_m210C`, `.crb_offSpine_m210C`), and validity excludes reserved
    borrows `res = false` (their lifetime would be dead; the argument of
    `Env.softSlotsEntry_m210C`). -/
theorem Env.SoftPromC_m316A.entry_m316A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω : Env} {ad : Bool} (hc : Ω.ClosedCycles)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) : Env.SoftPromC_m316A D L Φ Ω := by
  refine Env.SoftPromC_m316A.of_offSpine_m316A fun i x root P m _ hb hr hm => ?_
  rcases hm with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
      ⟨ℓ, α₀, α, τ_p, τs, β₀, β, τ₀, τ_f, rfl⟩
  · exact hc.cml_offSpine_m210C hb hr
  · exact hc.crb_offSpine_m210C hb hr
  · exfalso
    have hE : EnvRead Ω ⟨i, P⟩ (.resBorrow false ℓ α₀ α τ_p τs β₀ β τ₀ τ_f) :=
      EnvRead.iff_bindings.mpr ⟨_, _, hb, hr⟩
    have hv := hwf.allLive_read_hctx hE
    obtain ⟨Α, hw⟩ := hwf.wellFormed_of_envRead_hctx hE
    simp only [Value.AllValidLifetimes] at hv
    simp only [Value.WellFormed] at hw
    obtain ⟨-, -, -, hdead, -⟩ := hw
    have hα : BC.LftDead (Env.hctx Γ Ω) (some α) := by simpa using hdead
    cases hα with
    | dead he hn => cases he; exact hn hv.2.1
    | emptyDead he => cases he

/-! ### The promise half at the walk start -/

/-- **TCP-S at `(H₀, Γ.frozen)` at the START of the post-phase walk** (round m316A, EL-3 of
    `reports/bc3-wI-m285.md`; the re-parametrized `Env.TrackedCrossPromise.endPhase_iiik_m55A`):
    from `promise_landed` at the End's entry (`Env.PromiseLandedOuter.toTcpHid_m285I`,
    `H₀ = Ω.hidden.toFinset`) and the soft-slot promise fact there
    (`Env.SoftPromC_m316A.entry_m316A`), across the ending of the hard shared borrows, the
    checked run (`ReorgEnd.Checked.tcpSoft_m316A`: every give-back proved, the five soft ones from
    the carried soft-slot fact), the metadata End and the dead-hidden cleanup (field-free). Round
    m333B: the only open inputs are the slot fact `hS` (G-SLOT at the root) and the promise-slot
    fact `hPS` (`Env.EndRunPromSafe_m333B`), read by the arrivals' slot inheritance
    (`Value.PromiseLandedFree_m316A.slotS_m333B`) in place of the named propositions `hcov`
    (`Env.CoversHolderLink_m316A`) and `hlive` (`Env.TcpSlotLive_m316A`); both from the row
    `Env.P3DTransportOpen.outerSlotRobust` (round m430A: deleted; `hPS` from the theorem
    `Env.SimInvariant.endPromSafe_m427I`). -/
theorem Env.TrackedCrossPromise.walkStart_m316A {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hS : Env.EndRunSafe_m328B D Δ Γ Alpha Ω)
    (hPS : Env.EndRunPromSafe_m333B D Δ (fun _ => Ω.hidden.toFinset) (fun _ => Γ.frozen) Γ Alpha Ω) :
    Env.TrackedCrossPromise D (fun _ => Ω.hidden.toFinset) (fun _ => Γ.frozen)
      Ω'.dropDeadHidden := by
  have hP : Env.TrackedCrossPromise D (fun _ => Ω.hidden.toFinset) (fun _ => Γ.frozen) Ω :=
    Env.PromiseLandedOuter.toTcpHid_m285I
      (by simpa only [Env.consAnonList_nil] using hinv.promiseLandedOuter)
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hsp : Env.SoftPromC_m316A D (fun _ => Ω.hidden.toFinset) (fun _ => Γ.frozen) Ω :=
    Env.SoftPromC_m316A.entry_m316A hinv.closedCycles hwf
  have hLL : Env.LoansLandedOuter D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter
  have hshr := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω
  have hdl₀ : Env.DyingOuterLanded D (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    ((Env.P3D.of_landing_tuD (Env.DyingOuterLanded.of_loansLanded hLL hgroup)).shrEnvEnd hshr).2
  have hrun := hchecked.tcpSoft_m316A (fun _ _ _ hs => hs.chainSub_zero_m219A)
    (fun _ x hx => Env.hctx_frozen_live_tuD hgroup x (Finset.mem_union_left _ hx))
    ⟨hdl₀, Env.SoftSlotsC_m210C.endEntry_m284A hinv⟩ hS hPS
    ⟨hP.shrEnvEnd_m55A hshr, hsp.shrEnvEnd_m316A hshr⟩
  exact (hrun.1.endLifetimes_m55A hmetadata (hmetadata.chainSub_tuD 0)).dropDeadHidden_m55A

/-- The hidden lifetimes at the start of the post-phase walk are hidden at the End's entry (the
    End run keeps the hidden set, `ReorgEnd.hidden_iff`; the metadata End and the dead-hidden
    cleanup keep it too). -/
theorem Env.walkStart_hidden_m316A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_f Ω' : Env}
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω') :
    ∀ a, a ∈ Ω'.dropDeadHidden.hidden → a ∈ Ω.hidden.toFinset := by
  intro a ha
  rw [Env.hidden_dropDeadHidden, hmetadata.hidden_eq] at ha
  have hshr := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω
  exact List.mem_toFinset.mpr
    ((ReorgEnd.hidden_iff ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hshr).trans
      hchecked.toReorgEnd) a).mp ha)

/-- **The promise half (`promise_landed`, stored clause) at the START of the post-phase walk**
    (round m316A, EL-3): `Env.TrackedCrossPromise.walkStart_m316A` composed with the exit
    conversion `Env.PromiseLandedOuter.of_tcpHid_m285I` (through the proved member reduction
    `Env.PromiseLandedOuter.of_members_m270I`), given the walk start's member fact (`hmem`, B8's
    `Env.MembersUnexposed_m210C.endExit_m237A`) and `hidden_wf` there (`hlh`, `hhf`). Not wired
    itself: round m321A (EL-4, EL-5) carries TCP-S along the walk
    (`Env.TrackedCrossPromise.postWalkStep_m321A`) and B8 converts at the walk's exit; `hPS` is
    supplied there by the second part of the row `Env.P3DTransportOpen.outerSlotRobust`
    (`Env.endPromSafe_m333B`, round m333B; round m430A: both deleted, `hPS` is the theorem
    `Env.SimInvariant.endPromSafe_m427I`). -/
theorem Env.PromiseLandedOuter.walkStart_m316A {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hS : Env.EndRunSafe_m328B D Δ Γ Alpha Ω)
    (hPS : Env.EndRunPromSafe_m333B D Δ (fun _ => Ω.hidden.toFinset) (fun _ => Γ.frozen) Γ Alpha Ω)
    (hmem : Env.MembersUnexposed_m210C D (Γ.endLifetimes Alpha) Ω'.dropDeadHidden)
    (hlh : ∀ c ∈ (Γ.endLifetimes Alpha).live, c ∉ Ω'.dropDeadHidden.hidden)
    (hhf : ∀ a, a ∈ Ω'.dropDeadHidden.hidden → a ∉ (Γ.endLifetimes Alpha).frozen) :
    Env.PromiseLandedOuter D (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := by
  have hfr : (Γ.endLifetimes Alpha).frozen = Γ.frozen := hgroup.killSet_frozen
  have h : Env.TrackedCrossPromise D (fun _ => Ω.hidden.toFinset)
      (fun _ => (Γ.endLifetimes Alpha).frozen) Ω'.dropDeadHidden := by
    rw [hfr]
    exact Env.TrackedCrossPromise.walkStart_m316A hinv hgroup hchecked hmetadata hS hPS
  exact Env.PromiseLandedOuter.of_tcpHid_m285I h hmem hlh
    (Env.walkStart_hidden_m316A hchecked hmetadata) hhf

end BorrowCheck.LLBCA

end
