module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascadeFks
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenRename
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLowerHeader

/-!
# The End-exit kit across the live cascade (KI-b)

A step of the live cascade (`Env.ExitCascadeStep`: LOWER, NORM or an activated NORM) writes, at one
position of a named binding, a node that differs from the overwritten one only in a header field:
the current lifetime of a mutable borrow, or the header of an ADT value. So the fold anchors,
hidden lifetimes and pinned contents are kept, and no Forget-MutableBorrow fold appears: the kit's
`pmb_anchors_hidden` and `phi_fold_exists` are kept. Proof-side.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The node a cascade step writes and the one it overwrites: a mutable borrow whose current
    lifetime changes, an ADT value whose header changes, an activated reserved loan whose future
    type changes, a reserved loan with a current demoted, or (round m356B, ActHIDE) a shared loan
    whose visibility flag is cleared, or (round m468A, NUNFOLD) a folded ADT value with an empty
    hidden list and no anchor unfolded in place. -/
def Value.HeaderChange (old new : Value) : Prop :=
  (∃ (ℓ : LoanId) (α₀ : Lifetime) (α β : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      old = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧ new = .mutBorrow ℓ α₀ β τ_p_0 τ_p w) ∨
    (∃ (T : String) (n : Nat) (cons : Bool) (h h' : Option AdtHeader) (τs τs' : List BC.Ty)
      (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      old = .adt T n cons h τs vs ηs ζ φ ∧ new = .adt T n cons h' τs' vs ηs ζ φ) ∨
    (∃ (a β : Option Lifetime) (τ_p τ_c τ_f τ'_f : BC.Ty) (c : Value),
      old = .activatedResLoan a τ_p τ_c β τ_f c ∧ new = .activatedResLoan a τ_p τ_c β τ'_f c) ∨
    (∃ (ℓ : LoanId) (α₀ β₀ : Lifetime) (α β : Option Lifetime) (τ_p : BC.Ty) (v_c : Value)
      (vis : Bool) (τ_f : BC.Ty) (τs : List BC.Ty),
      old = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs ∧
        new = .resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) ∨
    (∃ (ℓ : LoanId) (γ : Option Lifetime) (w : Value),
      old = .shrLoan true ℓ γ w ∧ new = .shrLoan false ℓ γ w) ∨
    (∃ (T : String) (n : Nat) (h : AdtHeader) (τs : List BC.Ty) (vs : List Value) (φ : Bool),
      old = .adt T n false (some h) τs vs [] none φ ∧ new = .adt T n true none τs vs [] none false) ∨
    ∃ (a β : Option Lifetime) (τ_p τ_f τ'_p τ'_f : BC.Ty) (c : Value),
      old = .activatedResBorrow a τ_p β τ_f c ∧ new = .activatedResBorrow a τ'_p β τ'_f c

/-- What a header change keeps: the children, the folds, the hidden lifetimes and the dead
    anchors; it writes no pinned borrow, and a written ADT value keeps its constructor data. -/
theorem Value.HeaderChange.facts {old new : Value} (hc : old.HeaderChange new) :
    (∀ e, new.childAt e = old.childAt e) ∧ new.folds = old.folds ∧ new.hidden = old.hidden ∧
      (∀ ℓ α₀ β τ_p_0 τ_p τ_c u, new ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u) ∧
      (∀ K : BC.LftCtx, old.AnchorsDead K → new.AnchorsDead K) ∧
      ∀ T n cons hdr τs vs ηs ζ, new = .adt T n cons hdr τs vs ηs ζ true →
        ∃ hdr₀ τs₀, old = .adt T n cons hdr₀ τs₀ vs ηs ζ true := by
  rcases hc with ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩
  · refine ⟨fun e => (by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl), by simp [Value.folds],
      (by simp only [Value.hidden]), fun _ _ _ _ _ _ _ h => (by cases h),
      fun K hd => (by simpa only [Value.AnchorsDead] using hd), fun _ _ _ _ _ _ _ _ h => by cases h⟩
  · refine ⟨fun e => (by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl), by simp [Value.folds],
      (by simp only [Value.hidden]), fun _ _ _ _ _ _ _ h => (by cases h),
      fun K hd => (by simpa only [Value.AnchorsDead] using hd), fun _ _ _ _ _ _ _ _ he => ?_⟩
    simp only [Value.adt.injEq] at he
    obtain ⟨rfl, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ := he
    exact ⟨_, _, rfl⟩
  · refine ⟨fun e => (by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl), by simp [Value.folds],
      (by simp only [Value.hidden]), fun _ _ _ _ _ _ _ h => (by cases h),
      fun K hd => (by simpa only [Value.AnchorsDead] using hd), fun _ _ _ _ _ _ _ _ h => by cases h⟩
  · refine ⟨fun e => (by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl), by simp [Value.folds],
      (by simp only [Value.hidden]), fun _ _ _ _ _ _ _ h => (by cases h),
      fun K hd => (by simpa only [Value.AnchorsDead] using hd), fun _ _ _ _ _ _ _ _ h => by cases h⟩
  · refine ⟨fun e => (by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl), by simp [Value.folds],
      (by simp only [Value.hidden]), fun _ _ _ _ _ _ _ h => (by cases h),
      fun K hd => (by simpa only [Value.AnchorsDead] using hd), fun _ _ _ _ _ _ _ _ h => by cases h⟩
  · refine ⟨fun e => (by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl), by simp [Value.folds],
      (by simp only [Value.hidden]), fun _ _ _ _ _ _ _ h => (by cases h),
      fun K hd => (by simpa only [Value.AnchorsDead] using hd), fun _ _ _ _ _ _ _ _ h => ?_⟩
    simp only [Value.adt.injEq] at h
    exact absurd h.2.2.2.2.2.2.2.2 (by simp)
  · refine ⟨fun e => (by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl), by simp [Value.folds],
      (by simp only [Value.hidden]), fun _ _ _ _ _ _ _ h => (by cases h),
      fun K hd => (by simpa only [Value.AnchorsDead] using hd), fun _ _ _ _ _ _ _ _ h => by cases h⟩

/-- The header change of a LOWER (dead ↦ `∅`) or of an NRAISE: when the written node is an
    unanchored folded value, the overwritten one is the same folded value at some header (round
    m335A: at any type arguments, NRAISE re-chooses them), its BC view well formed. Vacuous for the
    other header changes. **Round m420A (NRAISE-L):** the clause "the lifetime arguments are equal
    in `Θ`" (and the context `Θ`) is dropped — NRAISE-L moves a live hidden lifetime argument to `∅` (crate HBV-L), where
    it is false; both readers (`Env.ExitKit.exitCascadeStep`, `WalkMeasure.lean`) discard the
    whole predicate. -/
def Value.LowerChange (D : BC.DeclCtx) (Δ : TyVarCtx) (old new : Value) : Prop :=
  ∀ T n αs' θ₀ τs vs ηs φ, new = .adt T n false (some (αs', θ₀)) τs vs ηs none φ →
    ∃ αs τs₀, old = .adt T n false (some (αs, θ₀)) τs₀ vs ηs none φ ∧
      (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs₀).WellFormed D Δ.toBC

private theorem map_ofOpt_eq_flatMap (l : List (Option Lifetime)) :
    List.map BC.LftVar.ofOpt l = List.flatMap (fun a => [Option.map BC.LftVar.free a]) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [BC.LftVar.ofOpt, ih]

/-- **A step of the live cascade is a write of a header change at a named binding**, below a header
    barrier (so the visible positions at or above it keep their BC view); a written folded value is
    a LOWER's or an NRAISE's (`Value.LowerChange`). Round m475B: or an ActMAT (a node inserted,
    `Env.ActMatStep_m475B`). -/
theorem Env.ExitCascadeStep.headerChange {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hD : D.WellFormed) (h : Env.ExitCascadeStep D Δ Γ Ω Ω') :
    (∃ (π : Path) (x : String) (root old new : Value),
      Ω.bindings[π.pos]? = some (.named x, root) ∧ EnvRead Ω π old ∧ EnvWrite Ω π new Ω' ∧
        old.HeaderChange new ∧
        (∀ ρ' v', Ω'.VisibleInBinding ρ' → (ρ' = π ∨ ∃ S : PathElems, S ≠ [] ∧ π = ρ' ++ S) →
          EnvRead Ω' ρ' v' → ∃ v, EnvRead Ω ρ' v ∧ v.toBC = v'.toBC) ∧
        Value.LowerChange D Δ old new) ∨ ∃ i, Env.ActMatStep_m475B D Δ Γ i Ω Ω' := by
  have key : ∀ {i : Nat} {x : String} {root out : Value} {Q P : PathElems} {T : String}
      {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
      {old new f' : Value}, Ω.bindings[i]? = some (.named x, root) →
      Read root Q (.adt T n false hd τs vs ηs ζ φ) →
      Write root Q (.adt T n false hd τs (vs.set k f') ηs ζ φ) out →
      Read vs[k] P old → Write vs[k] P new f' → old.HeaderChange new → Ω' = Ω.update i out →
      Value.LowerChange D Δ old new →
      (∃ (π : Path) (x : String) (root old new : Value),
        Ω.bindings[π.pos]? = some (.named x, root) ∧ EnvRead Ω π old ∧ EnvWrite Ω π new Ω' ∧
          old.HeaderChange new ∧
          (∀ ρ' v', Ω'.VisibleInBinding ρ' → (ρ' = π ∨ ∃ S : PathElems, S ≠ [] ∧ π = ρ' ++ S) →
            EnvRead Ω' ρ' v' → ∃ v, EnvRead Ω ρ' v ∧ v.toBC = v'.toBC) ∧
          Value.LowerChange D Δ old new) ∨ ∃ i, Env.ActMatStep_m475B D Δ Γ i Ω Ω' := by
    intro i x root out Q P T n hd τs vs ηs ζ φ k hk old new f' hget hrK hwK hrc hwP hs hΩ hshape
    subst hΩ
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    obtain ⟨hrπ, hwπ⟩ := EnvWrite.cascadeAt_insert hk (.base hl hrK) (.base hl hwK rfl) hrc hwP
    have hwAll : Write root (Q ++ .field k :: P) new out :=
      Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
    refine .inl ⟨_, x, root, old, new, hget, hrπ, hwπ, hs,
      Env.visAbove_of_barrier hget hrK Value.HeaderBarrier.folded Value.HeaderBarrier.folded hwK
        hwAll, hshape⟩
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH | hSA | hNU | hAM | hAU | hAR | hAB⟩ := h
  rotate_right 1
  · rcases hAB with hAB | hAB
    rotate_right 1
    · /- round m552A: ActLOWER-BA (the activated reserved borrow's header change, SYNC-A's
        container) -/
      obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, β, τ_p, τ_f, τ'_p, τ'_f, c₁, hget, hrK, hwK, hs,
        -, -, -, -, hrAll, hwAll, -, -, -, rfl⟩ := hAB.pos
      have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
      exact .inl ⟨⟨i, Q ++ .loan :: S⟩, x, root, _, _, hget, .base hl hrAll, .base hl hwAll rfl,
        .inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, _, rfl, rfl⟩))))),
        Env.visAbove_of_barrier hget hrK (Value.actStored_headerBarrier hs c').1
          (Value.actStored_headerBarrier hs c').2 hwK hwAll,
        fun _ _ _ _ _ _ _ _ h => by cases h⟩
    /- round m512A: ActLOWER-B (the activated reserved borrow's header change) -/
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, β, τ_p, τ_f, τ'_p, τ'_f,
        c, f', hget, -, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, hΩ⟩ := hAB
    exact key hk hget hrK hwK hrc hwP
      (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, _, rfl, rfl⟩)))))) hΩ
      fun _ _ _ _ _ _ _ _ h => by cases h
  rotate_right 1
  · /- round m483A: ActNRAISE (NRAISE's header change, SYNC-A's container) -/
    obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d, hget, -,
      hrK, hwK, hs, hc, hwfK, hS, hrc, hwP, -, -, -, -, -, -, -, rfl⟩ := hAR
    obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    refine .inl ⟨⟨i, Q ++ .loan :: S⟩, x, root, _, _, hget, .base hl hrAll, .base hl hwAll rfl,
      .inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩),
      Env.visAbove_of_barrier hget hrK (Value.actStored_headerBarrier hs c').1
        (Value.actStored_headerBarrier hs c').2 hwK hwAll, ?_⟩
    intro T' n' αs₁ θ' τs₁ vs' ηs' φ' he
    simp only [Value.adt.injEq, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -, ⟨rfl, rfl⟩, rfl, rfl, rfl, -, rfl⟩ := he
    have hwff := Value.actStored_wellFormed hs hc hwfK
    have hcwf := Value.WellFormed.read_at_spine hrc hwff (Value.LoanSpineAlong.foldedSpine S hS)
    have hbc := (hcwf.weak hD).toBCWF
    simp only [Value.toBC] at hbc
    exact ⟨αs, τs, rfl, map_ofOpt_eq_flatMap αs ▸ hbc⟩
  rotate_right 2
  · exact .inr ⟨i, hAM⟩
  rotate_right 1
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
      T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, hΩ⟩ := hNU
    refine key hk hget hrK hwK hrc hwP
      (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, rfl, rfl⟩)))))) hΩ ?_
    intro T' n' αs' θ' τs' vs' ηs' φ' he
    simp only [Value.adt.injEq] at he
    exact absurd he.2.2.1 (by simp)
  · /- round m477A: ActNUNFOLD (NUNFOLD's header change, SYNC-A's container) -/
    obtain ⟨x, root, out, Q, S, u, c, c', τ_s, T, n, hd, τs, vs, φ, hget, hrK, hwK, hs, -, -, -, -,
      hrAll, hwAll, -, -, -, -, -, rfl⟩ := hAU.pos
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    refine .inl ⟨⟨i, Q ++ .loan :: S⟩, x, root, _, _, hget, .base hl hrAll, .base hl hwAll rfl,
      .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, rfl, rfl⟩))))),
      Env.visAbove_of_barrier hget hrK (Value.actStored_headerBarrier hs c').1
        (Value.actStored_headerBarrier hs c').2 hwK hwAll, ?_⟩
    intro T' n' αs' θ' τs' vs' ηs' φ' he
    simp only [Value.adt.injEq] at he
    exact absurd he.2.2.1 (by simp)
  rotate_right 3
  · obtain ⟨x, root, out, Q, P, u, c, c', τ_s, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, hrK,
      hwK, hs, -, -, -, -, hrAll, hwAll, -, -, rfl⟩ := hAD.pos_m339A
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact .inl ⟨⟨i, Q ++ .loan :: P⟩, x, root, _, _, hget, .base hl hrAll, .base hl hwAll rfl,
      .inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl⟩))),
      Env.visAbove_of_barrier hget hrK (Value.actStored_headerBarrier hs c').1
        (Value.actStored_headerBarrier hs c').2 hwK hwAll,
      fun _ _ _ _ _ _ _ _ h => by cases h⟩
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, ℓ, γ, w, hget, hrK, hwK, hs, -, -, -, -, hrAll,
      hwAll, -, rfl⟩ := hAH.pos
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact .inl ⟨⟨i, Q ++ .loan :: S⟩, x, root, _, _, hget, .base hl hrAll, .base hl hwAll rfl,
      .inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl, rfl⟩)))),
      Env.visAbove_of_barrier hget hrK (Value.actStored_headerBarrier hs c').1
        (Value.actStored_headerBarrier hs c').2 hwK hwAll,
      fun _ _ _ _ _ _ _ _ h => by cases h⟩
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, hget, hrK, hwK, hs,
      -, -, -, -, hrAll, hwAll, -, -, -, rfl⟩ := hSA.pos
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact .inl ⟨⟨i, Q ++ .loan :: S⟩, x, root, _, _, hget, .base hl hrAll, .base hl hwAll rfl,
      .inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl, rfl⟩)),
      Env.visAbove_of_barrier hget hrK (Value.actStored_headerBarrier hs c').1
        (Value.actStored_headerBarrier hs c').2 hwK hwAll,
      fun _ _ _ _ _ _ _ _ h => by cases h⟩
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      vs₁, ηs₁, φ₁, T_d₁, -, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, hcwf, -,
      hΩ⟩ := hL
    refine key hk hget hrK hwK hrc hwP (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩)) hΩ
      ?_
    intro T' n' αs' θ' τs' vs' ηs' φ' he
    simp only [Value.adt.injEq, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -, ⟨rfl, rfl⟩, rfl, rfl, rfl, -, rfl⟩ := he
    have hbc := (hcwf.weak hD).toBCWF
    simp only [Value.toBC] at hbc
    exact ⟨αs₁, τs₁, rfl, map_ofOpt_eq_flatMap αs₁ ▸ hbc⟩
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, hΩ⟩ := hN.toF
    exact key hk hget hrK hwK hrc hwP (.inl ⟨_, _, _, _, _, _, _, rfl, rfl⟩) hΩ
      fun _ _ _ _ _ _ _ _ h => by cases h
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
      hc, -, -, hrc, hwP, -, -, -, -, rfl⟩ := hA
    obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact .inl ⟨⟨i, Q ++ .loan :: P⟩, x, root, _, _, hget, .base hl hrAll, .base hl hwAll rfl,
      .inl ⟨_, _, _, _, _, _, _, rfl, rfl⟩,
      Env.visAbove_of_barrier hget hrK (Value.actStored_headerBarrier hs c').1
        (Value.actStored_headerBarrier hs c').2 hwK hwAll,
      fun _ _ _ _ _ _ _ _ h => by cases h⟩
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, hΩ⟩ := hAL
    exact key hk hget hrK hwK hrc hwP (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl, rfl⟩))) hΩ
      fun _ _ _ _ _ _ _ _ h => by cases h
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, hΩ⟩ := hDm.toF
    exact key hk hget hrK hwK hrc hwP
      (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl⟩)))) hΩ
      fun _ _ _ _ _ _ _ _ h => by cases h
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      τs'₁, vs₁, ηs₁, φ₁, f', hget, -, hrK, hwK, hwfK, hP, hrc, hwP, -, -, -, -, -, -, -, -,
      hΩ⟩ := hNR
    refine key hk hget hrK hwK hrc hwP (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩)) hΩ
      ?_
    intro T' n' αs' θ' τs' vs' ηs' φ' he
    simp only [Value.adt.injEq, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -, ⟨rfl, rfl⟩, rfl, rfl, rfl, -, rfl⟩ := he
    obtain ⟨hwff, -⟩ := hwfK.foldedField hk
    have hcwf := Value.WellFormed.read_at_spine hrc hwff (Value.LoanSpineAlong.foldedSpine P hP)
    have hbc := (hcwf.weak hD).toBCWF
    simp only [Value.toBC] at hbc
    exact ⟨αs₁, τs₁, rfl, map_ofOpt_eq_flatMap αs₁ ▸ hbc⟩

/-- (round m475B) A shared loan's pinned borrows are its content's. -/
theorem Value.PmbAnchorsHidden.shrLoan_m475B {K : BC.LftCtx} {vis : Bool} {ℓ : LoanId}
    {ρ : Option Lifetime} {c : Value} (h : Value.PmbAnchorsHidden K c) :
    Value.PmbAnchorsHidden K (.shrLoan vis ℓ ρ c) := by
  intro Q ℓ' α₀ β τ_p_0 τ_p τ_c u hr hg
  cases Q with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e Q =>
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact h Q ℓ' α₀ β τ_p_0 τ_p τ_c u hdr hg
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- (round m475B) **ActMAT keeps the End-exit kit**: the materialized loan has its content's
    pinned borrows, folds and fold anchors. -/
theorem Env.ExitKit.actMat_m475B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (h : Env.ExitKit D Δ Γ Ω) (hs : Env.ActMatStep_m475B D Δ Γ i Ω Ω') :
    Env.ExitKit D Δ Γ Ω' := by
  obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, -, -, -, -, -, -, -, -, hrAll, hwAll, -,
    rfl⟩ := hs.pos_m475B
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c := .base hl hrAll
  have hw : EnvWrite Ω ⟨i, Q ++ [.loan]⟩ (.shrLoan true ℓ ρ c) (Ω.update i out) :=
    .base hl hwAll rfl
  refine ⟨h.pmbAnchorsHidden.envWrite hw hr
      (by rw [hw.hctx_eq hr (by simp only [Value.folds])])
      (Value.PmbAnchorsHidden.shrLoan_m475B (h.pmbAnchorsHidden.envRead hr))
      (fun _ hd => by simpa only [Value.AnchorsDead] using hd),
    Env.PhiFoldExists.envWrite_reads h.phiFoldExists hw fun {Q'} T n cons hdr τs vs ηs ζ hq => ?_⟩
  cases Q' with
  | nil => cases Read.det (.base rfl rfl) hq
  | cons e Q' =>
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hq
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact h.phiFoldExists (hr.append hdr)
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- **A step of the live cascade keeps the End-exit kit**: `pmb_anchors_hidden` (a write of
    a node with the same children and fold anchors, not pinned) and `phi_fold_exists` (the
    written node keeps its fold data). -/
theorem Env.ExitKit.exitCascadeStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hD : D.WellFormed) (h : Env.ExitKit D Δ Γ Ω)
    (hs : Env.ExitCascadeStep D Δ Γ Ω Ω') : Env.ExitKit D Δ Γ Ω' := by
  rcases hs.headerChange hD with ⟨π, x, root, old, new, hget, hr, hw, hc, -, -⟩ | ⟨i, hAM⟩
  rotate_right 1
  · exact h.actMat_m475B hAM
  obtain ⟨hch, hfolds, -, hnp, hdead, hadt⟩ := hc.facts
  refine ⟨h.pmbAnchorsHidden.envWrite hw hr (by rw [hw.hctx_eq hr hfolds])
      (Value.PmbAnchorsHidden.of_sameChildren hch hnp (h.pmbAnchorsHidden.envRead hr)) (fun _ => hdead _),
    Env.PhiFoldExists.envWrite_sameChildren h.phiFoldExists hr hw hch ?_⟩
  intro T n cons hdr τs vs ηs ζ he
  obtain ⟨hdr₀, τs₀, rfl⟩ := hadt T n cons hdr τs vs ηs ζ he
  exact h.phiFoldExists hr

/-- A run of the live cascade keeps the End-exit kit. -/
theorem Env.ExitKit.exitCascade {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hD : D.WellFormed) (h : Env.ExitKit D Δ Γ Ω)
    (hs : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω') : Env.ExitKit D Δ Γ Ω' := by
  induction hs with
  | refl => exact h
  | tail _ hlast ih => exact ih.exitCascadeStep hD hlast

end BorrowCheck.LLBCA

end
