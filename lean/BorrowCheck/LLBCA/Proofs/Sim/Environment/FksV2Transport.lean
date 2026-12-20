module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport

@[expose] public section

/-! # FKS v2 transport (`reports/bc3-spec-fks-v2.md` §4, R3)

The v2 body of `frozen_kill_steps` with its held clause (`Env.FrozenKillStepsHeld2`) splits into
one statement for every subject mutable borrow (`Env.FksMain`), whose live form is read under one
premise (`Env.FksLivePremise`: inside a folded value not hiding the initial lifetime, at a named or
a held binding, or, for a hidden initial lifetime, at a revealable position), and the outer-view
conjunct (`Env.FksOuter`). The transports below are the v2 twins of `Env.selfrefLinks_transport'`:
they relate the reads of the subject borrows by paths, and their live-form premises. -/

namespace BorrowCheck.LLBCA

/-- The subjects of `frozen_kill_steps`: a hidden, unprotected initial lifetime, or a borrow
    outside the current frame whose initial lifetime is neither frozen nor hidden. -/
def Env.FksSubject (Γ : BC.LftCtx) (Ω : Env) (π : Path) (α₀ : Lifetime) : Prop :=
  α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
    (Ω.OutsideCurFrame π ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)

/-- The live-form premise of FKS v2 at a path, named or among the `h` held bindings: inside a
    folded value not hiding `α₀`, or, for a hidden `α₀`, at a revealable position. -/
def Env.FksLivePremise (h : Nat) (Ω : Env) (π : Path) (α₀ : Lifetime) : Prop :=
  Ω.InsideFoldedNotHiding π α₀ ∨ Ω.InsideFoldedNotHidingHeld h π α₀ ∨
    (α₀ ∈ Ω.hidden.toFinset ∧ (Ω.RevealablePath π ∨ Env.RevealablePathHeld h Ω π))

/-- FKS v2, first conjunct and held clause, in one statement per subject borrow. -/
def Env.FksMain (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (h : Nat) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    Env.FksSubject Γ Ω π_b α₀ → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    ((α = none ∨ Env.FksLivePremise h Ω π_b α₀) → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p)

/-- FKS v2, second conjunct: the kill-step at the current lifetime of a borrow outside the
    current frame whose initial lifetime is not hidden and whose current lifetime or initial
    lifetime is not frozen. -/
def Env.FksOuter (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    Ω.OutsideCurFrame π_b ∧ α₀ ∉ Ω.hidden.toFinset ∧ α ∉ Ω.hidden.toFinset ∧
    (α ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some α)) ∅ w τ_p

/-- A held revealable position is not visible: its binding is anonymous. -/
theorem Env.RevealablePathHeld.not_visiblePath {h : Nat} {Ω : Env} {π : Path}
    (hi : Env.RevealablePathHeld h Ω π) : ¬ Ω.VisiblePath π := by
  obtain ⟨v, -, hv, -⟩ := hi
  rintro ⟨x, u, hu, -⟩
  rw [hv] at hu
  simp at hu

theorem Env.frozenKillStepsHeld2_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {h : Nat}
    {Ω : Env} :
    Env.FrozenKillStepsHeld2 D Δ Γ h Ω ↔ Env.FksMain D Δ Γ h Ω ∧ Env.FksOuter D Δ Γ Ω := by
  constructor
  · rintro ⟨⟨H₁, H₂⟩, Hh⟩
    refine ⟨fun π ℓ α₀ α τ0 τp w hr hnv hc hx => ?_, H₂⟩
    obtain ⟨h₁, h₂⟩ := H₁ π ℓ α₀ α τ0 τp w ⟨hr, hnv, hc, hx⟩
    refine ⟨fun hl => ?_, h₂⟩
    rcases hl with hl | hl | hl | ⟨hh, hl | hl⟩
    · exact h₁ (.inl hl)
    · exact h₁ (.inr (.inl hl))
    · exact Hh π ℓ α₀ α τ0 τp w hr hc hx (.inl hl)
    · exact h₁ (.inr (.inr ⟨hh, hl⟩))
    · exact Hh π ℓ α₀ α τ0 τp w hr hc hx (.inr ⟨hh, hl⟩)
  · rintro ⟨M, O⟩
    refine ⟨⟨fun π ℓ α₀ α τ0 τp w ⟨hr, hnv, hc, hx⟩ => ?_, O⟩, ?_⟩
    · obtain ⟨h₁, h₂⟩ := M π ℓ α₀ α τ0 τp w hr hnv hc hx
      refine ⟨fun hl => h₁ ?_, h₂⟩
      rcases hl with hl | hl | ⟨hh, hl⟩
      · exact .inl hl
      · exact .inr (.inl hl)
      · exact .inr (.inr (.inr ⟨hh, .inl hl⟩))
    · intro π ℓ α₀ α τ0 τp w hr hc hx hl
      have hnv : ¬ Ω.VisiblePath π := by
        rcases hl with hl | ⟨-, hl⟩
        · exact hl.not_visiblePath
        · exact hl.not_visiblePath
      refine (M π ℓ α₀ α τ0 τp w hr hnv hc hx).1 (.inr ?_)
      rcases hl with hl | ⟨hh, hl⟩
      · exact .inr (.inl hl)
      · exact .inr (.inr ⟨hh, .inr hl⟩)

/-- Build the held v2 body from its two parts. -/
theorem Env.FrozenKillStepsHeld2.of_parts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {h : Nat} {Ω : Env} (M : Env.FksMain D Δ Γ h Ω) (O : Env.FksOuter D Δ Γ Ω) :
    Env.FrozenKillStepsHeld2 D Δ Γ h Ω :=
  Env.frozenKillStepsHeld2_iff.mpr ⟨M, O⟩

theorem Env.FrozenKillStepsHeld2.main {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {h : Nat}
    {Ω : Env} (H : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) : Env.FksMain D Δ Γ h Ω :=
  (Env.frozenKillStepsHeld2_iff.mp H).1

theorem Env.FrozenKillStepsHeld2.outer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {h : Nat}
    {Ω : Env} (H : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) : Env.FksOuter D Δ Γ Ω :=
  (Env.frozenKillStepsHeld2_iff.mp H).2

/-- The held v2 body read through the alias of `sim_inv` (bridge `Env.FrozenKillSteps2W.real`
    until the flip). -/
theorem Env.SimInvariant.fks2 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {held : List Value} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ held Ω) :
    Env.FrozenKillStepsHeld2 D Δ Γ held.length (Env.consAnonList held Ω) :=
  hinv.frozenKillSteps2.real

/-- The held v2 body of an environment without mutable borrows. -/
theorem Env.FrozenKillStepsHeld2.of_noMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {h : Nat} {Ω : Env}
    (hmb : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value}, ¬ EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.FrozenKillStepsHeld2 D Δ Γ h Ω :=
  .of_parts (fun _ _ _ _ _ _ _ hr => absurd hr hmb)
    (fun _ _ _ _ _ _ _ ⟨hr, _⟩ => absurd hr hmb)

/-! ### BC headers under a write -/

/-- A write strictly below a folded value keeps it folded with the same metadata, and keeps the
    field `k` and its visibility along `S` when `S` does not strictly extend the write path. -/
theorem Write.foldedField_iff {old nv r : Value} {e₀ : PathElem} {S₀ : PathElems} {k : Nat}
    {S : PathElems} {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} (h : Write old (e₀ :: S₀) nv r)
    (hext : e₀ = .field k → ∀ (e : PathElem) (U : PathElems), S ≠ S₀ ++ e :: U) :
    (∃ υs υ, r = .adt T n false hdr τs υs ηs ζ φ ∧ υs[k]? = some υ ∧ υ.VisibleAlong S) ↔
      (∃ υs υ, old = .adt T n false hdr τs υs ηs ζ φ ∧ υs[k]? = some υ ∧ υ.VisibleAlong S) := by
  cases h with
  | base hP => cases hP
  | @fieldAdt v v_n out υ_f υ' Tau n' cons αs τs' υs ηs' ζ' φ' f projs Pi hv hf hP hout hw =>
      subst hv hout
      simp only [List.cons.injEq] at hP
      obtain ⟨rfl, rfl⟩ := hP
      by_cases hk : k = f
      · subst hk
        have hvis := hw.visibleAlong_iff S (hext rfl)
        constructor
        · rintro ⟨_, υ, he, hυ, hvυ⟩
          cases he
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hf).1] at hυ
          cases hυ
          exact ⟨_, υ_f, rfl, hf, hvis.mp hvυ⟩
        · rintro ⟨_, υ, he, hυ, hvυ⟩
          cases he
          rw [hf] at hυ
          cases hυ
          exact ⟨_, υ', rfl, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hf).1,
            hvis.mpr hvυ⟩
      · constructor
        · rintro ⟨_, υ, he, hυ, hvυ⟩
          cases he
          rw [List.getElem?_set_ne (Ne.symm hk)] at hυ
          exact ⟨_, υ, rfl, hυ, hvυ⟩
        · rintro ⟨_, υ, he, hυ, hvυ⟩
          cases he
          exact ⟨_, υ, rfl, by rw [List.getElem?_set_ne (Ne.symm hk)]; exact hυ, hvυ⟩
  | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
    | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | fieldTuple | fieldVariants | ifThenElse => simp_all

/-- A write keeps the visibility, in its binding, of every path that does not strictly extend
    the written one. -/
theorem EnvWrite.visibleInBinding_iff {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω') (q : Path)
    (hq : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) :
    Ω'.VisibleInBinding q ↔ Ω.VisibleInBinding q := by
  cases hw with
  | @base v v' hl hwrite hΩ =>
      subst hΩ
      obtain ⟨⟨b, r⟩, hp, hpv⟩ := Option.map_eq_some_iff.mp hl
      change r = v at hpv
      subst hpv
      unfold Env.VisibleInBinding
      rw [Env.bindings_update Ω π.pos v' hp]
      by_cases hpos : π.pos = q.pos
      · rw [← hpos, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hp).1, hp]
        have hQ : ∀ e S, q.projs ≠ π.projs ++ e :: S := by
          intro e S he
          apply hq e S
          obtain ⟨qp, qP⟩ := q
          obtain ⟨πp, πP⟩ := π
          simp only at hpos he
          subst hpos he
          rfl
        constructor
        · rintro ⟨b', u, hu, hvis⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl⟩ := hu
          exact ⟨_, r, rfl, (hwrite.visibleAlong_iff q.projs hQ).mp hvis⟩
        · rintro ⟨b', u, hu, hvis⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl⟩ := hu
          exact ⟨_, v', rfl, (hwrite.visibleAlong_iff q.projs hQ).mpr hvis⟩
      · rw [List.getElem?_set_ne hpos]

/-- `Env.VisibleUpToFoldedInBinding` under a write, as `EnvWrite.visibleInBinding_iff`. -/
theorem EnvWrite.visibleUpToFoldedInBinding_iff {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω') (q : Path)
    (hq : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) :
    Ω'.VisibleUpToFoldedInBinding q ↔ Ω.VisibleUpToFoldedInBinding q := by
  cases hw with
  | @base v v' hl hwrite hΩ =>
      subst hΩ
      obtain ⟨⟨b, r⟩, hp, hpv⟩ := Option.map_eq_some_iff.mp hl
      change r = v at hpv
      subst hpv
      unfold Env.VisibleUpToFoldedInBinding
      rw [Env.bindings_update Ω π.pos v' hp]
      by_cases hpos : π.pos = q.pos
      · rw [← hpos, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hp).1, hp]
        have hQ : ∀ e S, q.projs ≠ π.projs ++ e :: S := by
          intro e S he
          apply hq e S
          obtain ⟨qp, qP⟩ := q
          obtain ⟨πp, πP⟩ := π
          simp only at hpos he
          subst hpos he
          rfl
        constructor
        · rintro ⟨b', u, hu, hvis⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl⟩ := hu
          exact ⟨_, r, rfl, (hwrite.visibleAlongUpToFolded_iff q.projs hQ).mp hvis⟩
        · rintro ⟨b', u, hu, hvis⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl⟩ := hu
          exact ⟨_, v', rfl, (hwrite.visibleAlongUpToFolded_iff q.projs hQ).mpr hvis⟩
      · rw [List.getElem?_set_ne hpos]

/-- **A write keeps the BC header of a disjoint position**: its own BC view, or the declared type
    of the field of its nearest folded ancestor, which the write keeps (`Write.foldedField_iff`). -/
theorem EnvWrite.bcHeaderAt_iff {D : BC.DeclCtx} {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω') {q : Path} (hd : Path.Disjoint π q) {β : Option Lifetime}
    {P C : BC.Ty} : Ω'.BCHeaderAt D q β P C ↔ Ω.BCHeaderAt D q β P C := by
  have hq : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S) := fun e S he =>
    hd.1 ⟨by rw [he]; rfl, by rw [he]; exact List.prefix_append _ _⟩
  have hext : ∀ (Q : PathElems) (k : Nat) (S : PathElems) (s₀ : PathElem) (S'' : PathElems),
      q.projs = Q ++ .field k :: S → π = (⟨q.pos, Q⟩ : Path) ++ (s₀ :: S'') →
      s₀ = .field k → ∀ (e : PathElem) (U : PathElems), S ≠ S'' ++ e :: U := by
    intro Q k S s₀ S'' hQ hπ hs e U hS
    apply hq e U
    subst hs hS
    obtain ⟨qp, qP⟩ := q
    simp only at hQ
    subst hQ hπ
    change (⟨qp, Q ++ PathElem.field k :: (S'' ++ e :: U)⟩ : Path) =
      ⟨qp, (Q ++ PathElem.field k :: S'') ++ e :: U⟩
    simp
  have hvq : ∀ (Q : PathElems) (k : Nat) (S : PathElems), q.projs = Q ++ .field k :: S →
      (Ω'.VisibleUpToFoldedInBinding ⟨q.pos, Q⟩ ↔ Ω.VisibleUpToFoldedInBinding ⟨q.pos, Q⟩) := by
    intro Q k S hQ
    refine hw.visibleUpToFoldedInBinding_iff _ (fun e U he => hq e (U ++ .field k :: S) ?_)
    obtain ⟨qp, qP⟩ := q
    simp only at hQ
    subst hQ
    have h1 : qp = (π ++ (e :: U)).pos := congrArg Path.pos he
    have h2 : Q = (π ++ (e :: U)).projs := congrArg Path.projs he
    change (⟨qp, Q ++ PathElem.field k :: S⟩ : Path) = ⟨π.pos, π.projs ++ e :: (U ++ .field k :: S)⟩
    rw [h1, h2]
    change (⟨π.pos, (π.projs ++ e :: U) ++ PathElem.field k :: S⟩ : Path) = _
    simp
  constructor
  · intro h
    cases h with
    | visible hv hr he =>
        exact .visible ((hw.visibleInBinding_iff q hq).mp hv) ((EnvWrite.read_disjoint hw hd).mp hr)
          he
    | @folded π_f k R T n αs θ₀ τs vs ηs φ v T_d τf hpos hprojs hvf hr hk hvis hdecl hτf hst =>
        obtain ⟨ρp, Q⟩ := π_f
        simp only at hpos hprojs
        subst hpos
        have hvf₀ := (hvq Q k R.toLLBCA hprojs).mp hvf
        rcases EnvWrite.read_cases hw hr with ⟨-, hr₀⟩ | ⟨S', hρ, -⟩ |
            ⟨S', hπ, hne, old, hold, hW⟩
        · exact .folded (π_f := ⟨q.pos, Q⟩) rfl hprojs hvf₀ hr₀ hk hvis hdecl hτf hst
        · obtain ⟨e', S'', he⟩ := Path.strictExt_of_prefix hprojs hρ
          exact absurd he (hq e' S'')
        · cases S' with
          | nil => exact absurd rfl hne
          | cons s₀ S'' =>
              obtain ⟨vs', v', rfl, hk', hvis'⟩ :=
                (Write.foldedField_iff hW (hext Q k R.toLLBCA s₀ S'' hprojs hπ)).mp
                  ⟨vs, v, rfl, hk, hvis⟩
              exact .folded (π_f := ⟨q.pos, Q⟩) rfl hprojs hvf₀ hold hk' hvis' hdecl hτf hst
  · intro h
    cases h with
    | visible hv hr he =>
        exact .visible ((hw.visibleInBinding_iff q hq).mpr hv) ((EnvWrite.read_disjoint hw hd).mpr hr)
          he
    | @folded π_f k R T n αs θ₀ τs vs ηs φ v T_d τf hpos hprojs hvf hr hk hvis hdecl hτf hst =>
        obtain ⟨ρp, Q⟩ := π_f
        simp only at hpos hprojs
        subst hpos
        have hvf' := (hvq Q k R.toLLBCA hprojs).mpr hvf
        by_cases h1 : π.IsPrefix ⟨q.pos, Q⟩
        · obtain ⟨hp1, U, hU⟩ := h1
          have hρ : (⟨q.pos, Q⟩ : Path) = π ++ U := by
            obtain ⟨πp, πP⟩ := π
            simp only at hp1 hU
            subst hp1 hU
            rfl
          obtain ⟨e', S'', he⟩ := Path.strictExt_of_prefix hprojs hρ
          exact absurd he (hq e' S'')
        · by_cases h2 : (⟨q.pos, Q⟩ : Path).IsPrefix π
          · obtain ⟨hp2, U, hU⟩ := h2
            have hπeq : π = (⟨q.pos, Q⟩ : Path) ++ U := by
              obtain ⟨πp, πP⟩ := π
              simp only at hp2 hU
              subst hp2 hU
              rfl
            cases U with
            | nil => exact absurd ⟨hπeq ▸ rfl, by rw [hπeq]; simp⟩ h1
            | cons r₀ U' =>
                rw [hπeq] at hw
                obtain ⟨v₁, v₁', hr₁, hW, hw₀⟩ := EnvWrite.split hw
                have he := EnvRead.det hr₁ hr
                subst he
                obtain ⟨vs', v', hv', hk', hvis'⟩ :=
                  (Write.foldedField_iff hW (hext Q k R.toLLBCA r₀ U' hprojs hπeq)).mpr
                    ⟨vs, v, rfl, hk, hvis⟩
                subst hv'
                exact .folded (π_f := ⟨q.pos, Q⟩) rfl hprojs hvf' (EnvWrite.read_written hw₀) hk'
                  hvis' hdecl hτf hst
          · exact .folded (π_f := ⟨q.pos, Q⟩) rfl hprojs hvf'
              ((EnvWrite.read_disjoint hw ⟨h1, h2⟩).mpr hr) hk hvis hdecl hτf hst

/-- `header_ok` at a position disjoint from a write. -/
theorem EnvWrite.headerGoodOrNone_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω Ω' : Env} {π : Path}
    {nv : Value} (hw : EnvWrite Ω π nv Ω') {q : Path} (hd : Path.Disjoint π q) {Θ : BC.LftCtx} :
    Ω'.HeaderGoodOrNone D Δ q Θ ↔ Ω.HeaderGoodOrNone D Δ q Θ := by
  unfold Env.HeaderGoodOrNone
  simp only [hw.bcHeaderAt_iff hd]

/-! ### Generic transport -/

private theorem Env.fksHasType_of_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {v v₀ : Value} {τ : BC.Ty} (he : v.toBC = v₀.toBC) (ht : HasType D Δ Γ₀ ∅ v₀ τ) :
    HasType D Δ Γ₀ ∅ v τ := by
  unfold HasType at ht ⊢
  rw [he]
  exact ht

/-- **Transport of `Env.FksMain`, up to BC views** (the v2 twin of `Env.selfrefLinks_transport'`):
    every subject borrow of the new environment is a subject borrow of the old one, with the same
    signature and BC view, whose exemption is kept and whose live-form premise is reflected. -/
theorem Env.FksMain.transport' {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {h h' : Nat}
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω)
    (hmb : ∀ {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω'.VisiblePath π' →
      Env.FksSubject Γ Ω' π' α₀ →
      ∃ π w₀, EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ w.toBC = w₀.toBC ∧
        ¬ Ω.VisiblePath π ∧ Env.FksSubject Γ Ω π α₀ ∧
        (Ω.InsideFoldedHidingChain π α₀ → Ω'.InsideFoldedHidingChain π' α₀) ∧
        (Env.FksLivePremise h' Ω' π' α₀ → Env.FksLivePremise h Ω π α₀))
    (hf : Env.FksMain D Δ Γ h Ω) : Env.FksMain D Δ Γ h' Ω' := by
  intro π' ℓ α₀ α τ0 τp w hr hnv hc hx
  obtain ⟨π, w₀, hr₀, he, hnv₀, hc₀, hins, hlp⟩ := hmb hr hnv hc
  obtain ⟨h₁, h₂⟩ := hf π ℓ α₀ α τ0 τp w₀ hr₀ hnv₀ hc₀ (fun hi => hx (hins hi))
  rw [hW]
  exact ⟨fun hl => Env.fksHasType_of_toBC he (h₁ (hl.imp_right hlp)),
    fun hα => Env.fksHasType_of_toBC he (h₂ hα)⟩

/-- **Transport of `Env.FksOuter`, up to BC views**: every borrow of the outer-view class of the
    new environment is one of the old one, with the same signature and BC view. -/
theorem Env.FksOuter.transport' {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω)
    (hmb : ∀ {π' : Path} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead Ω' π' (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) → ¬ Ω'.VisiblePath π' →
      Ω'.OutsideCurFrame π' → α₀ ∉ Ω'.hidden.toFinset → α ∉ Ω'.hidden.toFinset →
      ∃ π w₀, EnvRead Ω π (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w₀) ∧ w.toBC = w₀.toBC ∧
        ¬ Ω.VisiblePath π ∧ Ω.OutsideCurFrame π ∧ α₀ ∉ Ω.hidden.toFinset ∧ α ∉ Ω.hidden.toFinset)
    (hf : Env.FksOuter D Δ Γ Ω) : Env.FksOuter D Δ Γ Ω' := by
  rintro π' ℓ α₀ α τ0 τp w ⟨hr, hnv, ho, hh, hαh, hf'⟩
  obtain ⟨π, w₀, hr₀, he, hnv₀, ho₀, hh₀, hαh₀⟩ := hmb hr hnv ho hh hαh
  rw [hW]
  exact Env.fksHasType_of_toBC he (hf π ℓ α₀ α τ0 τp w₀ ⟨hr₀, hnv₀, ho₀, hh₀, hαh₀, hf'⟩)

/-- **Transport of the held v2 body** (`Env.FksMain.transport'` and `Env.FksOuter.transport'`). -/
theorem Env.FrozenKillStepsHeld2.transport' {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {h h' : Nat}
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω)
    (hmb : ∀ {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω'.VisiblePath π' →
      Env.FksSubject Γ Ω' π' α₀ →
      ∃ π w₀, EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ w.toBC = w₀.toBC ∧
        ¬ Ω.VisiblePath π ∧ Env.FksSubject Γ Ω π α₀ ∧
        (Ω.InsideFoldedHidingChain π α₀ → Ω'.InsideFoldedHidingChain π' α₀) ∧
        (Env.FksLivePremise h' Ω' π' α₀ → Env.FksLivePremise h Ω π α₀))
    (hmbO : ∀ {π' : Path} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead Ω' π' (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) → ¬ Ω'.VisiblePath π' →
      Ω'.OutsideCurFrame π' → α₀ ∉ Ω'.hidden.toFinset → α ∉ Ω'.hidden.toFinset →
      ∃ π w₀, EnvRead Ω π (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w₀) ∧ w.toBC = w₀.toBC ∧
        ¬ Ω.VisiblePath π ∧ Ω.OutsideCurFrame π ∧ α₀ ∉ Ω.hidden.toFinset ∧ α ∉ Ω.hidden.toFinset)
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) : Env.FrozenKillStepsHeld2 D Δ Γ h' Ω' :=
  .of_parts (hf.main.transport' hW hmb) (hf.outer.transport' hW hmbO)

/-! ### Context changes -/

/-- `Env.FksMain` across a context change that keeps the hidden lifetimes' context
    (`Env.hctx`) growing (`BC.Ctx.Le`), the protected lifetimes growing and the frozen lifetimes
    shrinking back. -/
theorem Env.FksMain.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {h : Nat}
    {Ω : Env} (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω))
    (hP : Env.prot Γ Ω ⊆ Env.prot Γ' Ω) (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hf : Env.FksMain D Δ Γ h Ω) : Env.FksMain D Δ Γ' h Ω := by
  intro π ℓ α₀ α τ0 τp w hr hnv hc hx
  have hc' : Env.FksSubject Γ Ω π α₀ :=
    hc.imp (fun h' => Finset.sdiff_subset_sdiff subset_rfl hP h')
      fun h' => ⟨h'.1, fun hm => h'.2 (Finset.union_subset_union hfrozen subset_rfl hm)⟩
  obtain ⟨h₁, h₂⟩ := hf π ℓ α₀ α τ0 τp w hr hnv hc' hx
  exact ⟨fun hl => HasType.mono hle (h₁ hl), fun hα => HasType.mono (hle.kill _) (h₂ hα)⟩

/-- `Env.FksOuter` across a context change as `Env.FksMain.mono`. -/
theorem Env.FksOuter.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω)) (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hf : Env.FksOuter D Δ Γ Ω) : Env.FksOuter D Δ Γ' Ω := by
  rintro π ℓ α₀ α τ0 τp w ⟨hr, hnv, ho, hh, hαh, hα⟩
  exact HasType.mono (hle.kill _) (hf π ℓ α₀ α τ0 τp w ⟨hr, hnv, ho, hh, hαh,
    hα.imp (fun h hm => h (hfrozen hm)) (fun h hm => h (hfrozen hm))⟩)

/-- The held v2 body across a context change (`Env.FksMain.mono`, `Env.FksOuter.mono`). -/
theorem Env.FrozenKillStepsHeld2.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {h : Nat} {Ω : Env} (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω))
    (hP : Env.prot Γ Ω ⊆ Env.prot Γ' Ω) (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) : Env.FrozenKillStepsHeld2 D Δ Γ' h Ω :=
  .of_parts (hf.main.mono hle hP hfrozen) (hf.outer.mono hle hfrozen)

/-! ### Revealable positions under pushes -/

theorem Env.revealablePath_consAnon_succ {w : Value} {Ω : Env} {k : Nat} {P : PathElems} :
    (Env.consAnon w Ω).RevealablePath ⟨k + 1, P⟩ ↔ Ω.RevealablePath ⟨k, P⟩ := by
  simp [Env.RevealablePath, Env.bindings_consAnon]

theorem Env.not_revealablePath_consAnon_zero {w : Value} {Ω : Env} {P : PathElems} :
    ¬ (Env.consAnon w Ω).RevealablePath ⟨0, P⟩ := by
  simp [Env.RevealablePath, Env.bindings_consAnon]

theorem Env.revealablePathHeld_consAnon_succ {w : Value} {Ω : Env} {h k : Nat}
    {P : PathElems} :
    Env.RevealablePathHeld (h + 1) (Env.consAnon w Ω) ⟨k + 1, P⟩ ↔
      Env.RevealablePathHeld h Ω ⟨k, P⟩ := by
  simp only [Env.RevealablePathHeld, Env.bindings_consAnon, List.getElem?_cons_succ]
  constructor
  · rintro ⟨v, hlt, hv, hr, hn⟩
    exact ⟨v, by omega, hv, hr, hn⟩
  · rintro ⟨v, hlt, hv, hr, hn⟩
    exact ⟨v, by omega, hv, hr, hn⟩

theorem Env.revealablePathHeld_consAnon_zero {w : Value} {Ω : Env} {h : Nat}
    {P : PathElems} :
    Env.RevealablePathHeld (h + 1) (Env.consAnon w Ω) ⟨0, P⟩ ↔
      w.RevealableAlong P ∧ ¬ w.VisibleAlong P := by
  simp [Env.RevealablePathHeld, Env.bindings_consAnon]

/-- The live-form premise at a binding below a pushed value, read back below the push. -/
theorem Env.FksLivePremise.consAnon_succ {w : Value} {Ω : Env} {h k : Nat} {P : PathElems}
    {α₀ : Lifetime} (hH : α₀ ∈ (Env.consAnon w Ω).hidden → α₀ ∈ Ω.hidden)
    (hl : Env.FksLivePremise (h + 1) (Env.consAnon w Ω) ⟨k + 1, P⟩ α₀) :
    Env.FksLivePremise h Ω ⟨k, P⟩ α₀ := by
  rcases hl with hl | hl | ⟨hh, hl⟩
  · exact .inl (Env.insideFoldedNotHiding_consAnon_succ.mp hl)
  · exact .inr (.inl (Env.insideFoldedNotHidingHeld_consAnon_succ.mp hl))
  · refine .inr (.inr ⟨List.mem_toFinset.mpr (hH (List.mem_toFinset.mp hh)), ?_⟩)
    exact hl.imp Env.revealablePath_consAnon_succ.mp Env.revealablePathHeld_consAnon_succ.mp

/-- **Pushing an anonymous value without hidden lifetimes or mutable borrows** (a literal, a
    copy) keeps the held v2 body (twin of `Env.selfrefFields_consAnon_of_noMutBorrow`). -/
theorem Env.FrozenKillStepsHeld2.consAnon_of_noMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {w : Value} {h : Nat} (hhid : w.hidden = [])
    (hmb : ∀ {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {u : Value}, ¬ Read w P (.mutBorrow ℓ α₀ α τ_p_0 τ_p u))
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) :
    Env.FrozenKillStepsHeld2 D Δ Γ (h + 1) (Env.consAnon w Ω) := by
  have hH : ∀ a, a ∈ (Env.consAnon w Ω).hidden ↔ a ∈ Ω.hidden := by
    intro a
    rw [Env.hidden_consAnon, hhid, List.nil_append]
  have hHf : ∀ a, a ∈ (Env.consAnon w Ω).hidden.toFinset ↔ a ∈ Ω.hidden.toFinset := by
    intro a
    simp only [List.mem_toFinset, hH]
  have hA : ∀ p ∈ Ω.anchors, p ∈ (Env.consAnon w Ω).anchors := fun p hp => by
    rw [Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hhid, List.nil_append]
    exact hp
  have hch := fun α₀ => Env.chain_mono (fun x hx => (hH x).mpr hx) hA α₀
  have hP : Env.prot Γ Ω ⊆ Env.prot Γ (Env.consAnon w Ω) := Env.prot_mono_of_anchors subset_rfl hA
  refine hf.transport' (Env.hctx_consAnon_of_hidden_nil hhid) ?_ ?_
  · intro π' ℓ α₀ α τ0 τp u hr hnv hcond
    obtain ⟨k, P⟩ := π'
    cases k with
    | zero => exact absurd (consAnon_envRead_zero.mp hr) hmb
    | succ k =>
        refine ⟨_, u, consAnon_envRead_succ.mp hr, rfl,
          fun hv => hnv (Env.visiblePath_consAnon_succ.mpr hv), ?_,
          Env.InsideFoldedHidingChain.transport (hch _)
            fun _ => Env.insideFoldedHiding_consAnon_succ.mpr,
          fun hl => hl.consAnon_succ fun hm => (hH _).mp hm⟩
        rcases hcond with hc | ⟨ho, hn⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hc
          exact .inl (Finset.mem_sdiff.mpr ⟨(hHf _).mp h1, fun hp => h2 (hP hp)⟩)
        · refine .inr ⟨Env.outsideCurFrame_consAnon_succ.mp ho, fun hm => hn ?_⟩
          rcases Finset.mem_union.mp hm with hm | hm
          · exact Finset.mem_union_left _ hm
          · exact Finset.mem_union_right _ ((hHf _).mpr hm)
  · intro π' ℓ α₀ α τ0 τp u hr hnv ho hh hαh
    obtain ⟨k, P⟩ := π'
    cases k with
    | zero => exact absurd (consAnon_envRead_zero.mp hr) hmb
    | succ k =>
        exact ⟨_, u, consAnon_envRead_succ.mp hr, rfl,
          fun hv => hnv (Env.visiblePath_consAnon_succ.mpr hv),
          Env.outsideCurFrame_consAnon_succ.mp ho, fun hm => hh ((hHf _).mpr hm),
          fun hm => hαh ((hHf _).mpr hm)⟩

/-! ### Revealable positions -/

/-- The children a revealable path enters: those of a path visible up to folded values, and the
    content of an activated reserved borrow. -/
def Value.revealableChildAt : Value → PathElem → Option Value
  | .activatedResBorrow _ _ _ _ v, .loan => some v
  | v, e => v.upToFoldedChildAt e

theorem Value.revealableChildAt_of_ne {v : Value} {e : PathElem}
    (h : ∀ a b c d u, v ≠ .activatedResBorrow a b c d u) :
    v.revealableChildAt e = v.upToFoldedChildAt e := by
  cases v with
  | activatedResBorrow a b c d u => exact absurd rfl (h a b c d u)
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | bot
    | fnPtr | ifThenElse | variants => rfl

theorem Value.revealableAlong_nil (v : Value) : v.RevealableAlong [] := by
  simp [Value.RevealableAlong]

theorem Value.revealableAlong_cons {v : Value} {e : PathElem} {P : PathElems} :
    v.RevealableAlong (e :: P) ↔ ∃ c, v.revealableChildAt e = some c ∧ c.RevealableAlong P := by
  cases v with
  | resLoan res =>
      cases res with
      | false | true =>
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.RevealableAlong, Value.revealableChildAt, Value.upToFoldedChildAt]
  | activatedResBorrow =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        simp [Value.RevealableAlong, Value.revealableChildAt, Value.upToFoldedChildAt]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt | bot | fnPtr
    | ifThenElse | variants =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        simp [Value.RevealableAlong, Value.revealableChildAt, Value.upToFoldedChildAt]

theorem Value.childAt_of_revealableChildAt {v c : Value} {e : PathElem}
    (h : v.revealableChildAt e = some c) : v.childAt e = some c := by
  cases v with
  | activatedResBorrow =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        simp_all [Value.revealableChildAt, Value.upToFoldedChildAt, Value.childAt]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | bot
    | fnPtr | ifThenElse | variants => exact Value.childAt_of_upToFoldedChildAt h

/-- A path visible up to folded values is revealable. -/
theorem Value.VisibleAlongUpToFolded.revealable {v : Value} {P : PathElems}
    (h : v.VisibleAlongUpToFolded P) : v.RevealableAlong P := by
  induction P generalizing v with
  | nil => exact Value.revealableAlong_nil v
  | cons e P ih =>
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlongUpToFolded_cons.mp h
      refine Value.revealableAlong_cons.mpr ⟨c, ?_, ih hcv⟩
      cases v with
      | activatedResBorrow => simp [Value.upToFoldedChildAt] at hc
      | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
        | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
        | deadShrBorrow | resBorrow | cyclicResBorrow | resLoan | activatedResLoan
        | cyclicResLoan | box | adt | bot | fnPtr | ifThenElse | variants => exact hc

/-- A visible path is revealable. -/
theorem Value.VisibleAlong.revealable {v : Value} {P : PathElems} (h : v.VisibleAlong P) :
    v.RevealableAlong P :=
  h.upToFolded.revealable

/-- Revealability along `P ++ Q` splits at the value read at `P`. -/
theorem Read.revealableAlong_append {v r : Value} {P : PathElems} (h : Read v P r)
    (Q : PathElems) : v.RevealableAlong (P ++ Q) ↔ v.RevealableAlong P ∧ r.RevealableAlong Q := by
  induction P generalizing v with
  | nil =>
      have he := Read.det h (.base rfl rfl)
      subst he
      simp [Value.revealableAlong_nil]
  | cons e P ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h
      have hvc : ∀ c', v.revealableChildAt e = some c' → c' = c := fun c' h' =>
        Option.some.inj ((Value.childAt_of_revealableChildAt h').symm.trans hc)
      simp only [List.cons_append, Value.revealableAlong_cons]
      constructor
      · rintro ⟨c', hc', hv⟩
        obtain rfl := hvc c' hc'
        exact ⟨⟨c', hc', ((ih hcr).mp hv).1⟩, ((ih hcr).mp hv).2⟩
      · rintro ⟨⟨c', hc', hv⟩, hr⟩
        obtain rfl := hvc c' hc'
        exact ⟨c', hc', (ih hcr).mpr ⟨hv, hr⟩⟩

/-- A write at `P` keeps the revealability of every path that does not strictly extend `P`. -/
theorem Write.revealableAlong_iff {v nv out : Value} {P : PathElems} (h : Write v P nv out)
    (Q : PathElems) (hQ : ∀ e S, Q ≠ P ++ e :: S) :
    out.RevealableAlong Q ↔ v.RevealableAlong Q := by
  induction h generalizing Q with
  | base hP hout =>
      subst hP
      cases Q with
      | nil => simp [Value.revealableAlong_nil]
      | cons e S => exact absurd rfl (hQ e S)
  | @fieldTuple v₀ nv₀ out₀ v_i v_i' vs i P₀ Pi hv hg hP hout hw ih =>
      subst hv hP hout
      have hlt : i < vs.length := (List.getElem?_eq_some_iff.mp hg).1
      cases Q with
      | nil => simp [Value.revealableAlong_nil]
      | cons e Q =>
          cases e with
          | field j =>
              by_cases hj : i = j
              · subst hj
                simp only [Value.revealableAlong_cons, Value.revealableChildAt,
                  Value.upToFoldedChildAt, List.getElem?_set_self hlt, hg, Option.some.injEq,
                  exists_eq_left']
                exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
              · simp [Value.revealableAlong_cons, Value.revealableChildAt,
                  Value.upToFoldedChildAt, List.getElem?_set_ne hj]
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.RevealableAlong]
  | @fieldAdt v₀ nv₀ out₀ υ_f υ' T n cons αs τs υs ηs ζ φ f P₀ Pi hv hg hP hout hw ih =>
      subst hv hP hout
      have hlt : f < υs.length := (List.getElem?_eq_some_iff.mp hg).1
      cases Q with
      | nil => simp [Value.revealableAlong_nil]
      | cons e Q =>
          cases e with
          | field j =>
              by_cases hj : f = j
              · subst hj
                simp only [Value.revealableAlong_cons, Value.revealableChildAt,
                  Value.upToFoldedChildAt, List.getElem?_set_self hlt, hg, Option.some.injEq,
                  exists_eq_left']
                exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
              · simp [Value.revealableAlong_cons, Value.revealableChildAt,
                  Value.upToFoldedChildAt, List.getElem?_set_ne hj]
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.RevealableAlong]
  | @fieldVariants v₀ nv₀ out₀ υ_f υ' T n τs υs V f P₀ Pi hv hg hP hout hw ih =>
      subst hv hP hout
      have hlt : f < υs.length := (List.getElem?_eq_some_iff.mp hg).1
      cases Q with
      | nil => simp [Value.revealableAlong_nil]
      | cons e Q =>
          cases e with
          | field j =>
              by_cases hj : f = j
              · subst hj
                simp only [Value.revealableAlong_cons, Value.revealableChildAt,
                  Value.upToFoldedChildAt, List.getElem?_set_self hlt, hg, Option.some.injEq,
                  exists_eq_left']
                exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
              · simp [Value.revealableAlong_cons, Value.revealableChildAt,
                  Value.upToFoldedChildAt, List.getElem?_set_ne hj]
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.RevealableAlong]
  | @resLoan v₀ nv₀ out₀ v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ_f τs P₀ Pi hv hP hout hw ih =>
      subst hv hP hout
      cases Q with
      | nil => simp [Value.revealableAlong_nil]
      | cons e Q =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  simp only [Value.revealableAlong_cons, Value.revealableChildAt,
                    Value.upToFoldedChildAt, Option.some.injEq, exists_eq_left']
                  exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
              | deref | bot | var | cycle | field | ifThenElse => simp [Value.RevealableAlong]
          | false => simp [Value.RevealableAlong]
  | var | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | bot | deadMutBorrow | deadShrBorrow | activatedResLoan
    | cyclicResLoan =>
      rename_i hv hP hout hw ih
      subst hv hP hout
      cases Q with
      | nil => simp [Value.revealableAlong_nil]
      | cons e Q =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.RevealableAlong]
  | derefBox | derefMutBorrow =>
      rename_i hv hP hout hw ih
      subst hv hP hout
      cases Q with
      | nil => simp [Value.revealableAlong_nil]
      | cons e Q =>
          cases e with
          | loan | bot | var | cycle | field | ifThenElse => simp [Value.RevealableAlong]
          | deref =>
              simp only [Value.revealableAlong_cons, Value.revealableChildAt,
                Value.upToFoldedChildAt, Option.some.injEq, exists_eq_left']
              exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
  | fakeMutLoan | shrLoan | activatedResBorrow =>
      rename_i hv hP hout hw ih
      subst hv hP hout
      cases Q with
      | nil => simp [Value.revealableAlong_nil]
      | cons e Q =>
          cases e with
          | deref | bot | var | cycle | field | ifThenElse => simp [Value.RevealableAlong]
          | loan =>
              simp only [Value.revealableAlong_cons, Value.revealableChildAt,
                Value.upToFoldedChildAt, Option.some.injEq, exists_eq_left']
              exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))
  | ifThenElse =>
      rename_i hv hP hout hw ih
      subst hv hP hout
      cases Q with
      | nil => simp [Value.revealableAlong_nil]
      | cons e Q =>
          cases e with
          | deref | loan | bot | var | cycle | field => simp [Value.RevealableAlong]
          | ifThenElse =>
              simp only [Value.revealableAlong_cons, Value.revealableChildAt,
                Value.upToFoldedChildAt, Option.some.injEq, exists_eq_left']
              exact ih Q (fun e S hQ' => hQ e S (by simp [hQ']))

/-! ### Revealable positions under writes -/

private theorem Path.projs_ne_of_ne_append {q π : Path} (hp : q.pos = π.pos)
    (hq : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) :
    ∀ e S, q.projs ≠ π.projs ++ e :: S := by
  intro e S he
  apply hq e S
  obtain ⟨qp, qP⟩ := q
  obtain ⟨πp, πP⟩ := π
  simp only at hp he
  subst hp he
  rfl

/-- A write keeps the revealability of every path that does not strictly extend the written
    one. -/
theorem EnvWrite.revealablePath_iff {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω') (q : Path)
    (hq : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) :
    Ω'.RevealablePath q ↔ Ω.RevealablePath q := by
  by_cases hp : q.pos = π.pos
  · obtain ⟨b, r, out, hb, hb', hW⟩ := hw.binding_cases
    have hval := hW.revealableAlong_iff q.projs (Path.projs_ne_of_ne_append hp hq)
    simp only [Env.RevealablePath, hp, hb, hb', Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨x, v, ⟨rfl, rfl⟩, hal⟩
      exact ⟨x, r, ⟨rfl, rfl⟩, hval.mp hal⟩
    · rintro ⟨x, v, ⟨rfl, rfl⟩, hal⟩
      exact ⟨x, out, ⟨rfl, rfl⟩, hval.mpr hal⟩
  · simp only [Env.RevealablePath, hw.bindings_getElem?_ne hp]

/-- The held revealable positions at a path only depend on the binding of that path. -/
theorem Env.RevealablePathHeld.of_binding_eq {h : Nat} {Ω Ω' : Env} {π : Path}
    (hb : Ω'.bindings[π.pos]? = Ω.bindings[π.pos]?) (hi : Env.RevealablePathHeld h Ω π) :
    Env.RevealablePathHeld h Ω' π := by
  obtain ⟨v, hlt, hv, hr, hn⟩ := hi
  exact ⟨v, hlt, by rw [hb]; exact hv, hr, hn⟩

theorem Env.RevealablePathHeld.mono {h h' : Nat} {Ω : Env} {π : Path} (hh : h ≤ h')
    (hi : Env.RevealablePathHeld h Ω π) : Env.RevealablePathHeld h' Ω π := by
  obtain ⟨v, hlt, hv, hr, hn⟩ := hi
  exact ⟨v, by omega, hv, hr, hn⟩

/-- The held revealable positions only depend on the held bindings. -/
theorem Env.RevealablePathHeld.of_bindings {h : Nat} {Ω Ω' : Env} {π : Path}
    (hb : ∀ i < h, Ω'.bindings[i]? = Ω.bindings[i]?) (hi : Env.RevealablePathHeld h Ω π) :
    Env.RevealablePathHeld h Ω' π := by
  obtain ⟨v, hlt, hv, hr, hn⟩ := hi
  exact ⟨v, hlt, by rw [hb _ hlt]; exact hv, hr, hn⟩

theorem Env.not_revealablePathHeld_zero {Ω : Env} {π : Path} :
    ¬ Env.RevealablePathHeld 0 Ω π := fun ⟨_, hlt, _⟩ => Nat.not_lt_zero _ hlt

/-- A write keeps the held revealable positions that do not strictly extend the written path. -/
theorem Env.RevealablePathHeld.envWrite_iff {h : Nat} {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω') (q : Path)
    (hq : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) :
    Env.RevealablePathHeld h Ω' q ↔ Env.RevealablePathHeld h Ω q := by
  by_cases hp : q.pos = π.pos
  · obtain ⟨b, r, out, hb, hb', hW⟩ := hw.binding_cases
    have hQ := Path.projs_ne_of_ne_append hp hq
    have hval := hW.revealableAlong_iff q.projs hQ
    have hvis := hW.visibleAlong_iff q.projs hQ
    simp only [Env.RevealablePathHeld, hp, hb, hb', Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨v, hlt, ⟨rfl, rfl⟩, hal, hn⟩
      exact ⟨r, hlt, ⟨rfl, rfl⟩, hval.mp hal, fun h => hn (hvis.mpr h)⟩
    · rintro ⟨v, hlt, ⟨rfl, rfl⟩, hal, hn⟩
      exact ⟨out, hlt, ⟨rfl, rfl⟩, hval.mpr hal, fun h => hn (hvis.mp h)⟩
  · exact ⟨fun hi => hi.of_binding_eq (hw.bindings_getElem?_ne hp).symm,
      fun hi => hi.of_binding_eq (hw.bindings_getElem?_ne hp)⟩

/-- The live-form premise is kept by a write, backwards, on the paths that do not strictly extend
    the written one, when the written path is visible and the hidden lifetimes are kept. -/
theorem Env.FksLivePremise.envWrite_back {h : Nat} {Ω Ω' : Env} {π q : Path} {nv : Value}
    {α₀ : Lifetime} (hw : EnvWrite Ω π nv Ω')
    (hq : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S))
    (hH : α₀ ∈ Ω'.hidden → α₀ ∈ Ω.hidden) (hl : Env.FksLivePremise h Ω' q α₀) :
    Env.FksLivePremise h Ω q α₀ := by
  rcases hl with hl | hl | ⟨hh, hl⟩
  · exact .inl ((hw.insideFoldedNotHiding_iff q hq).mp hl)
  · exact .inr (.inl ((Env.InsideFoldedNotHidingHeld.envWrite_iff hw q hq).mp hl))
  · refine .inr (.inr ⟨List.mem_toFinset.mpr (hH (List.mem_toFinset.mp hh)), ?_⟩)
    exact hl.imp (hw.revealablePath_iff q hq).mp (Env.RevealablePathHeld.envWrite_iff hw q hq).mp

/-- The live-form premise is monotone in the number of held bindings. -/
theorem Env.FksLivePremise.mono_held {h h' : Nat} {Ω : Env} {π : Path} {α₀ : Lifetime}
    (hh : h ≤ h') (hl : Env.FksLivePremise h Ω π α₀) : Env.FksLivePremise h' Ω π α₀ := by
  rcases hl with hl | hl | ⟨hx, hl⟩
  · exact .inl hl
  · exact .inr (.inl (hl.mono hh))
  · exact .inr (.inr ⟨hx, hl.imp_right (·.mono hh)⟩)

/-- The held v2 body is monotone in the number of held bindings. -/
theorem Env.FrozenKillStepsHeld2.mono_held {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {h h' : Nat} {Ω : Env} (hh : h' ≤ h) (hf : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) :
    Env.FrozenKillStepsHeld2 D Δ Γ h' Ω := by
  refine .of_parts (fun π ℓ α₀ α τ0 τp w hr hnv hc hx => ?_) hf.outer
  obtain ⟨h₁, h₂⟩ := hf.main π ℓ α₀ α τ0 τp w hr hnv hc hx
  exact ⟨fun hl => h₁ (hl.imp_right (·.mono_held hh)), h₂⟩

/-! ### (O): the generic current-frame transport -/

theorem EnvRead.of_bindings_getElem?_eq {Ω Ω' : Env} {π : Path} {v : Value}
    (hb : Ω'.bindings[π.pos]? = Ω.bindings[π.pos]?) (h : EnvRead Ω' π v) : EnvRead Ω π v := by
  cases h with
  | base hl hrd => exact .base (by simpa [Env.lookup, hb] using hl) hrd

theorem Env.visiblePath_of_bindings_getElem?_eq {Ω Ω' : Env} {π : Path}
    (hb : Ω'.bindings[π.pos]? = Ω.bindings[π.pos]?) :
    Ω'.VisiblePath π ↔ Ω.VisiblePath π := by
  simp only [Env.VisiblePath, hb]

/-- **(O) across any change of the current frame**: the outer-view conjunct only reads the
    bindings outside the current frame. It survives a change that keeps them and the length of
    the current frame, keeps the hidden lifetimes, grows `Γ^Ω` (`BC.Ctx.Le`) and the frozen
    lifetimes. -/
theorem Env.FksOuter.of_outer_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω Ω' : Env}
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hb : ∀ i, Ω.curFrame.bindings.length ≤ i → Ω'.bindings[i]? = Ω.bindings[i]?)
    (hH : ∀ a ∈ Ω.hidden, a ∈ Ω'.hidden)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω')) (hfrozen : Γ.frozen ⊆ Γ'.frozen)
    (hf : Env.FksOuter D Δ Γ Ω) : Env.FksOuter D Δ Γ' Ω' := by
  rintro π ℓ α₀ α τ0 τp w ⟨hr, hnv, ho, hh, hαh, hα⟩
  have ho₀ : Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at ho ⊢
    omega
  have hbπ := hb π.pos ho₀
  refine HasType.mono (hle.kill _) (hf π ℓ α₀ α τ0 τp w ⟨hr.of_bindings_getElem?_eq hbπ,
    fun hv => hnv ((Env.visiblePath_of_bindings_getElem?_eq hbπ).mpr hv), ho₀,
    fun hm => hh (List.mem_toFinset.mpr (hH _ (List.mem_toFinset.mp hm))),
    fun hm => hαh (List.mem_toFinset.mpr (hH _ (List.mem_toFinset.mp hm))),
    hα.imp (fun h hm => h (hfrozen hm)) (fun h hm => h (hfrozen hm))⟩)

/-- (O) across a write in the current frame (`Env.FksOuter.of_outer_eq`). -/
theorem Env.FksOuter.envWrite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {nv : Value} (hw : EnvWrite Ω π nv Ω')
    (hlt : π.pos < Ω.curFrame.bindings.length) (hH : ∀ a ∈ Ω.hidden, a ∈ Ω'.hidden)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω')) (hf : Env.FksOuter D Δ Γ Ω) :
    Env.FksOuter D Δ Γ Ω' :=
  hf.of_outer_eq hw.curFrame_bindings_length
    (fun i hi => hw.bindings_getElem?_ne (by omega)) hH hle subset_rfl

/-- **Replacing a leaf at a visible path** by a leaf without mutable borrows, keeping the folded
    values (twin of `Env.selfrefFields_replaceLeaf`). -/
theorem Env.FrozenKillStepsHeld2.replaceLeaf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {old nv : Value} {h : Nat}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nv Ω') (hvis : Ω.VisiblePath π)
    (hln : ∀ e, nv.childAt e = none)
    (hnmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {u : Value}, Value.mutBorrow ℓ α₀ α τ_p_0 τ_p u ≠ nv)
    (hfolds : nv.folds = old.folds) (hf : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) :
    Env.FrozenKillStepsHeld2 D Δ Γ h Ω' := by
  have hHeq : Ω'.hidden = Ω.hidden :=
    hw.hidden_eq hr (by rw [Value.hidden_eq_folds, Value.hidden_eq_folds, hfolds])
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω := id (hw.hctx_eq hr hfolds)
  have hlen := hw.curFrame_bindings_length
  have hout : ∀ q, Ω'.OutsideCurFrame q ↔ Ω.OutsideCurFrame q := fun q => by
    unfold Env.OutsideCurFrame
    rw [hlen]
  have hnoext : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  have hvis' : Ω'.VisiblePath π := (hw.visiblePath_iff π hnoext).mpr hvis
  have hprefix : ∀ {q : Path} {S : PathElems} {r : Value}, π = q ++ S →
      EnvRead Ω' q r → Ω'.VisiblePath q := by
    intro q S r hπ hrq
    rw [hπ] at hvis'
    exact ((hrq.visiblePath_append S).mp hvis').1
  have hA := hw.anchors_mem_of_folds hr hfolds
  have hch := fun α₀ => Env.chain_mono (fun x hx => hHeq ▸ hx) hA α₀
  have hP : Env.prot Γ Ω ⊆ Env.prot Γ Ω' := Env.prot_mono_of_anchors subset_rfl hA
  have hqext : ∀ {q : Path}, Path.Disjoint π q →
      ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S) := fun hd e S he =>
    hd.1 ⟨by rw [he]; rfl, by rw [he]; exact List.prefix_append _ _⟩
  refine hf.transport' hW ?_ ?_
  · intro q ℓ α₀ α τ_p_0 τ_p w hq hnv hcond
    rcases EnvWrite.read_cases hw hq with ⟨hd, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, hπ, -, -, -, -⟩
    · refine ⟨q, w, hr₀, rfl, fun hv => hnv ((hw.visiblePath_iff q (hqext hd)).mpr hv), ?_,
        Env.InsideFoldedHidingChain.transport (hch _)
          fun _ => (hw.insideFoldedHiding_iff q (hqext hd)).mpr,
        fun hl => Env.FksLivePremise.envWrite_back hw (hqext hd) (fun hm => hHeq ▸ hm) hl⟩
      rcases hcond with hc | ⟨ho, hn⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hc
        exact .inl (Finset.mem_sdiff.mpr ⟨by rwa [hHeq] at h1, fun hp => h2 (hP hp)⟩)
      · exact .inr ⟨(hout q).mp ho, by rwa [hHeq] at hn⟩
    · exact absurd (Read.leaf_eq hln hS) hnmb
    · exact absurd (hprefix hπ hq) hnv
  · intro q ℓ α₀ α τ_p_0 τ_p w hq hnv ho hh hαh
    rcases EnvWrite.read_cases hw hq with ⟨hd, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, hπ, -, -, -, -⟩
    · exact ⟨q, w, hr₀, rfl, fun hv => hnv ((hw.visiblePath_iff q (hqext hd)).mpr hv),
        (hout q).mp ho, by rwa [hHeq] at hh, by rwa [hHeq] at hαh⟩
    · exact absurd (Read.leaf_eq hln hS) hnmb
    · exact absurd (hprefix hπ hq) hnv

/-- **Moving the value at a visible path onto the stack**, leaving a leaf without mutable borrows
    or hidden lifetimes (twin of `Env.selfrefFields_moveOut`). -/
theorem Env.FrozenKillStepsHeld2.moveOut {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {v nv : Value} {h : Nat}
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π nv Ω') (hvis : Ω.VisiblePath π)
    (hleaf : ∀ e, nv.childAt e = none)
    (hnmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {u : Value}, Value.mutBorrow ℓ α₀ α τ_p_0 τ_p u ≠ nv)
    (hhid : nv.hidden = []) (hp : Ω.HiddenPinned Γ) (hf : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) :
    Env.FrozenKillStepsHeld2 D Δ Γ (h + 1) (Env.consAnon v Ω') := by
  have hH : ∀ a, a ∈ (Env.consAnon v Ω').hidden ↔ a ∈ Ω.hidden :=
    Env.mem_hidden_movePlace hr hw hhid rfl
  have hHf : ∀ a, a ∈ (Env.consAnon v Ω').hidden.toFinset ↔ a ∈ Ω.hidden.toFinset :=
    fun a => by simp only [List.mem_toFinset, hH]
  have hW : Env.hctx Γ (Env.consAnon v Ω') = Env.hctx Γ Ω :=
    id (Env.hctx_movePlace Γ hr hw hhid)
  have hnoext : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  have hvis' : Ω'.VisiblePath π := (hw.visiblePath_iff π hnoext).mpr hvis
  have hlen := hw.curFrame_bindings_length
  have hprefix : ∀ {q : Path} {S : PathElems} {r : Value}, π = q ++ S →
      EnvRead Ω' q r → Ω'.VisiblePath q := by
    intro q S r hπ hrq
    rw [hπ] at hvis'
    exact ((hrq.visiblePath_append S).mp hvis').1
  have hout : ∀ q, Ω'.OutsideCurFrame q ↔ Ω.OutsideCurFrame q := fun q => by
    unfold Env.OutsideCurFrame
    rw [hlen]
  have hqext : ∀ {q : Path}, Path.Disjoint π q →
      ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S) := fun hd e S he =>
    hd.1 ⟨by rw [he]; rfl, by rw [he]; exact List.prefix_append _ _⟩
  have hPeq : Env.prot Γ (Env.consAnon v Ω') = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl (Env.anchors_movePlace hr hw hhid)
  have hch := fun α₀ => Env.chain_mono (fun x hx => (hH x).mpr hx)
    (fun p hp => (Env.anchors_movePlace hr hw hhid p).mpr hp) α₀
  have hπR : ∀ {P : PathElems}, v.RevealableAlong P → Ω.RevealablePath ⟨π.pos, π.projs ++ P⟩ := by
    intro P hP
    obtain ⟨x, root, hget, hva⟩ := hvis
    refine ⟨x, root, hget, ?_⟩
    cases hr with
    | base hl hrd =>
        simp only [Env.lookup, hget, Option.map_some, Option.some.injEq] at hl
        subst hl
        exact (hrd.revealableAlong_append P).mpr ⟨hva.revealable, hP⟩
  refine hf.transport' hW ?_ ?_
  · intro π' ℓ α₀ α τ_p_0 τ_p w hr' hnv hcond
    obtain ⟨k, P⟩ := π'
    cases k with
    | zero =>
        have hread := consAnon_envRead_zero.mp hr'
        obtain ⟨hα, hnp⟩ : α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot Γ Ω := by
          rcases hcond with hc | ⟨hout', -⟩
          · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hc
            exact ⟨(hH α₀).mp (List.mem_toFinset.mp h1), hPeq ▸ h2⟩
          · exact absurd hout' Env.not_outsideCurFrame_consAnon_zero
        obtain ⟨πp, πP⟩ := π
        obtain ⟨hnv₀, -⟩ := Env.frozenKillPremise_of_unprotected (Γ := Γ) hp
          (hr.append hread) hα hnp
        refine ⟨⟨πp, πP ++ P⟩, w, hr.append hread, rfl, hnv₀,
          .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hα, hnp⟩), fun hi => ?_, ?_⟩
        · refine Env.InsideFoldedHidingChain.transport (hch _) (fun _ hi => ?_) hi
          have h0 := Env.InsideFoldedHiding.of_visible_append (Ω' := Env.consAnon v Ω')
            (π' := ⟨0, []⟩) (P := P) hvis hr
            (fun Q r hQ => consAnon_envRead_zero.mpr (by simpa using hQ)) hi
          simpa using h0
        · rintro (hl | hl | ⟨-, hl | hl⟩)
          · exact absurd hl Env.not_insideFoldedNotHiding_consAnon_zero
          · exact .inl (Env.InsideFoldedNotHiding.of_visible_read hr hvis
              (Env.insideFoldedNotHidingHeld_consAnon_zero.mp hl))
          · exact absurd hl Env.not_revealablePath_consAnon_zero
          · exact .inr (.inr ⟨List.mem_toFinset.mpr hα,
              .inl (hπR (Env.revealablePathHeld_consAnon_zero.mp hl).1)⟩)
    | succ k =>
        have hr₁ := consAnon_envRead_succ.mp hr'
        rcases EnvWrite.read_cases hw hr₁ with ⟨hd, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, hπ, -, -, -, -⟩
        · have hq := hqext hd
          refine ⟨_, w, hr₀, rfl, fun hv₀ => hnv (Env.visiblePath_consAnon_succ.mpr
              ((hw.visiblePath_iff _ hq).mpr hv₀)), ?_,
            Env.InsideFoldedHidingChain.transport (hch _) fun _ hi =>
              Env.insideFoldedHiding_consAnon_succ.mpr (hi.write_disjoint hw hvis hd), ?_⟩
          · rcases hcond with hc | ⟨ho, hn⟩
            · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hc
              exact .inl (Finset.mem_sdiff.mpr ⟨(hHf _).mp h1, fun hp' => h2 (hPeq ▸ hp')⟩)
            · refine .inr ⟨(hout _).mp (Env.outsideCurFrame_consAnon_succ.mp ho), fun hm => hn ?_⟩
              rcases Finset.mem_union.mp hm with hm | hm
              · exact Finset.mem_union_left _ hm
              · exact Finset.mem_union_right _ ((hHf _).mpr hm)
          · rintro (hl | hl | ⟨hh, hl | hl⟩)
            · exact .inl ((hw.insideFoldedNotHiding_iff _ hq).mp
                (Env.insideFoldedNotHiding_consAnon_succ.mp hl))
            · exact .inr (.inl ((Env.insideFoldedNotHidingHeld_consAnon_succ.mp hl).envWrite_back
                hw hvis))
            · exact .inr (.inr ⟨(hHf _).mp hh,
                .inl ((hw.revealablePath_iff _ hq).mp (Env.revealablePath_consAnon_succ.mp hl))⟩)
            · exact .inr (.inr ⟨(hHf _).mp hh, .inr ((Env.RevealablePathHeld.envWrite_iff hw _
                hq).mp (Env.revealablePathHeld_consAnon_succ.mp hl))⟩)
        · exact absurd (Read.leaf_eq hleaf hS) hnmb
        · exact absurd (Env.visiblePath_consAnon_succ.mpr (hprefix hπ hr₁)) hnv
  · intro π' ℓ α₀ α τ_p_0 τ_p w hr' hnv ho hh hαh
    obtain ⟨k, P⟩ := π'
    cases k with
    | zero => exact absurd ho Env.not_outsideCurFrame_consAnon_zero
    | succ k =>
        have hr₁ := consAnon_envRead_succ.mp hr'
        rcases EnvWrite.read_cases hw hr₁ with ⟨hd, hr₀⟩ | ⟨S, -, hS⟩ | ⟨S, hπ, -, -, -, -⟩
        · exact ⟨_, w, hr₀, rfl, fun hv₀ => hnv (Env.visiblePath_consAnon_succ.mpr
              ((hw.visiblePath_iff _ (hqext hd)).mpr hv₀)),
            (hout _).mp (Env.outsideCurFrame_consAnon_succ.mp ho),
            fun hm => hh ((hHf _).mpr hm), fun hm => hαh ((hHf _).mpr hm)⟩
        · exact absurd (Read.leaf_eq hleaf hS) hnmb
        · exact absurd (Env.visiblePath_consAnon_succ.mpr (hprefix hπ hr₁)) hnv

/-- **Moves** (`Op-Move`): `Env.FrozenKillStepsHeld2.moveOut` leaving `⊥`. -/
theorem Env.FrozenKillStepsHeld2.move {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {v : Value} {τ : BC.Ty} {h : Nat}
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π (.bot none τ) Ω') (hvis : Ω.VisiblePath π)
    (hp : Ω.HiddenPinned Γ) (hf : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) :
    Env.FrozenKillStepsHeld2 D Δ Γ (h + 1) (Env.consAnon v Ω') :=
  hf.moveOut hr hw hvis (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun he => by cases he) rfl hp

/-! ### Revealable positions under wraps -/

theorem Value.revealableChildAt_of_visibleChildAt {v c : Value} {e : PathElem}
    (h : v.visibleChildAt e = some c) : v.revealableChildAt e = some c := by
  cases v with
  | activatedResBorrow =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt
    | bot | fnPtr | ifThenElse | variants =>
      exact Value.upToFoldedChildAt_of_visibleChildAt h

private theorem Write.revealable_unwrap {r out nv v_a : Value} {P S' : PathElems} {e₀ : PathElem}
    (hW : Write r P nv out) (hrd : Read r P v_a)
    (hchild : ∀ e c, nv.childAt e = some c ↔ e = e₀ ∧ c = v_a)
    (hvchild : nv.visibleChildAt e₀ = some v_a) :
    (out.RevealableAlong (P ++ e₀ :: S') → r.RevealableAlong (P ++ S')) ∧
      (r.VisibleAlong (P ++ S') → out.VisibleAlong (P ++ e₀ :: S')) := by
  have hno : ∀ e S, P ≠ P ++ e :: S := fun e S he => by
    have := congrArg List.length he
    simp at this
  constructor
  · intro hR
    obtain ⟨hP, hn⟩ := (hW.readback.revealableAlong_append (e₀ :: S')).mp hR
    obtain ⟨c, hc, hcS⟩ := Value.revealableAlong_cons.mp hn
    obtain ⟨-, rfl⟩ := (hchild _ _).mp (Value.childAt_of_revealableChildAt hc)
    exact (hrd.revealableAlong_append S').mpr ⟨(hW.revealableAlong_iff P hno).mp hP, hcS⟩
  · intro hV
    obtain ⟨hP, hS⟩ := (Read.visibleAlong_append hrd S').mp hV
    exact (Read.visibleAlong_append hW.readback (e₀ :: S')).mpr
      ⟨(hW.visibleAlong_iff P hno).mpr hP, Value.visibleAlong_cons.mpr ⟨v_a, hvchild, hS⟩⟩

/-- Revealability below a value wrapped in place, read back without the wrapper's projection. -/
theorem Env.RevealablePath.unwrap {Ω Ω' : Env} {π : Path} {v_a nv : Value} {e₀ : PathElem}
    {S' : PathElems} (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π nv Ω')
    (hchild : ∀ e c, nv.childAt e = some c ↔ e = e₀ ∧ c = v_a)
    (hvchild : nv.visibleChildAt e₀ = some v_a)
    (h : Ω'.RevealablePath (π ++ (e₀ :: S'))) : Ω.RevealablePath (π ++ S') := by
  obtain ⟨b, r, out, hb, hb', hW⟩ := hw.binding_cases
  obtain ⟨x, u, hu, hR⟩ := h
  have hrd : Read r π.projs v_a := by
    cases hr with
    | base hl hrd =>
        simp only [Env.lookup, hb, Option.map_some, Option.some.injEq] at hl
        subst hl
        exact hrd
  change Ω'.bindings[π.pos]? = _ at hu
  rw [hb'] at hu
  simp only [Option.some.injEq, Prod.mk.injEq] at hu
  obtain ⟨rfl, rfl⟩ := hu
  exact ⟨x, r, hb, (Write.revealable_unwrap hW hrd hchild hvchild).1 hR⟩

/-- `Env.RevealablePath.unwrap` for the held revealable positions. -/
theorem Env.RevealablePathHeld.unwrap {h : Nat} {Ω Ω' : Env} {π : Path} {v_a nv : Value}
    {e₀ : PathElem} {S' : PathElems} (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π nv Ω')
    (hchild : ∀ e c, nv.childAt e = some c ↔ e = e₀ ∧ c = v_a)
    (hvchild : nv.visibleChildAt e₀ = some v_a)
    (hi : Env.RevealablePathHeld h Ω' (π ++ (e₀ :: S'))) :
    Env.RevealablePathHeld h Ω (π ++ S') := by
  obtain ⟨b, r, out, hb, hb', hW⟩ := hw.binding_cases
  obtain ⟨u, hlt, hu, hR, hnV⟩ := hi
  have hrd : Read r π.projs v_a := by
    cases hr with
    | base hl hrd =>
        simp only [Env.lookup, hb, Option.map_some, Option.some.injEq] at hl
        subst hl
        exact hrd
  change Ω'.bindings[π.pos]? = _ at hu
  rw [hb'] at hu
  simp only [Option.some.injEq, Prod.mk.injEq] at hu
  obtain ⟨rfl, rfl⟩ := hu
  have hu := Write.revealable_unwrap (S' := S') hW hrd hchild hvchild
  exact ⟨r, hlt, hb, hu.1 hR, fun hv => hnV (hu.2 hv)⟩

/-- A path never strictly extends one of its strict extensions. -/
private theorem Path.not_strict_extends_of_prefix {q π : Path} {S : PathElems}
    (hπ : π = q ++ S) (hne : S ≠ []) : ∀ (e : PathElem) (S' : PathElems), q ≠ π ++ (e :: S') := by
  intro e S' he
  have h1 : q.projs = π.projs ++ e :: S' := congrArg Path.projs he
  have h2 : π.projs = q.projs ++ S := congrArg Path.projs hπ
  have h3 := congrArg List.length h1
  rw [h2, List.length_append, List.length_append, List.length_cons] at h3
  have : S.length ≠ 0 := by simpa using hne
  omega

private theorem Path.append_cons_eq (q : Path) (e : PathElem) (S : PathElems) :
    q ++ (e :: S) = q ++ [e] ++ S := by
  obtain ⟨p, P⟩ := q
  show (⟨p, P ++ e :: S⟩ : Path) = ⟨p, (P ++ [e]) ++ S⟩
  simp

/-- **Wraps in place** (twin of `Env.selfrefFields_wrap`): replacing the value read at a path by a
    value holding it as its only, visible child. Either the path is visible, or the wrapper keeps
    the BC view. -/
theorem Env.FrozenKillStepsHeld2.wrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {v_a nv : Value} {e₀ : PathElem} {h : Nat}
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π nv Ω')
    (hchild : ∀ e c, nv.childAt e = some c ↔ e = e₀ ∧ c = v_a)
    (hvchild : nv.visibleChildAt e₀ = some v_a)
    (hnmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {u : Value}, Value.mutBorrow ℓ α₀ α τ_p_0 τ_p u ≠ nv)
    (hfolds : nv.folds = v_a.folds)
    (hcase : Ω.VisiblePath π ∨ nv.toBC = v_a.toBC)
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) : Env.FrozenKillStepsHeld2 D Δ Γ h Ω' := by
  have hHeq : Ω'.hidden = Ω.hidden :=
    hw.hidden_eq hr (by rw [Value.hidden_eq_folds, Value.hidden_eq_folds, hfolds])
  have hHf : ∀ a, a ∈ Ω'.hidden.toFinset ↔ a ∈ Ω.hidden.toFinset := fun a => by rw [hHeq]
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω := id (hw.hctx_eq hr hfolds)
  have hlen := hw.curFrame_bindings_length
  have hout : ∀ q, Ω'.OutsideCurFrame q ↔ Ω.OutsideCurFrame q := fun q => by
    unfold Env.OutsideCurFrame
    rw [hlen]
  have hnoext : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  have hvisπ : Ω.VisiblePath π → Ω'.VisiblePath π := (hw.visiblePath_iff π hnoext).mpr
  have hnvread : ∀ {S : PathElems} {r : Value}, Read nv S r →
      r = nv ∨ ∃ S', S = e₀ :: S' ∧ Read v_a S' r := by
    intro S r hS
    cases S with
    | nil => exact Or.inl (Read.det hS (.base rfl rfl))
    | cons e S' =>
        obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hS
        obtain ⟨rfl, rfl⟩ := (hchild e c).mp hc
        exact Or.inr ⟨S', rfl, hcS⟩
  have habove : ∀ {q : Path} {S : PathElems} {old r : Value}, π = q ++ S →
      EnvRead Ω q old → Write old S nv r → nv.toBC = v_a.toBC → r.toBC = old.toBC := by
    intro q S old r hπ hq hW hbc
    have hr' : EnvRead Ω ⟨q.pos, q.projs ++ S⟩ v_a := by
      rw [hπ] at hr
      exact hr
    obtain ⟨m, hm, hmS⟩ := EnvRead.split hr'
    have he : m = old := EnvRead.det hm hq
    subst he
    exact hW.toBC_congr hmS hbc
  have hPeq : Env.prot Γ Ω' = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl (hw.anchors_iff_of_folds hr hfolds)
  have hch := fun α₀ => Env.chain_mono (fun x hx => hHeq ▸ hx)
    (hw.anchors_mem_of_folds hr hfolds) α₀
  have hsubj : ∀ {q : Path} {α₀ : Lifetime}, Env.FksSubject Γ Ω' q α₀ →
      Env.FksSubject Γ Ω q α₀ := by
    intro q α₀ hc
    unfold Env.FksSubject at hc ⊢
    rwa [hout, hPeq, hHeq] at hc
  have hqext : ∀ {q : Path}, Path.Disjoint π q →
      ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S) := fun hd e S he =>
    hd.1 ⟨by rw [he]; rfl, by rw [he]; exact List.prefix_append _ _⟩
  refine hf.transport' hW ?_ ?_
  · intro q ℓ α₀ α τ_p_0 τ_p w hq hnv hcond
    rcases EnvWrite.read_cases hw hq with ⟨hd, hr₀⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne, old, hold, hW⟩
    · exact ⟨q, w, hr₀, rfl, fun hv => hnv ((hw.visiblePath_iff q (hqext hd)).mpr hv),
        hsubj hcond, Env.InsideFoldedHidingChain.transport (hch _)
          fun _ => (hw.insideFoldedHiding_iff q (hqext hd)).mpr,
        Env.FksLivePremise.envWrite_back hw (hqext hd) fun hm => hHeq ▸ hm⟩
    · rcases hnvread hS with he | ⟨S', rfl, hS'⟩
      · exact absurd he hnmb
      · have hnvr : EnvRead Ω' π nv := EnvWrite.read_written hw
        have hrs : EnvRead Ω (π ++ S') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
          obtain ⟨πp, πP⟩ := π
          exact hr.append hS'
        refine ⟨π ++ S', w, hrs, rfl, fun hv => hnv ?_, ?_, fun hi => ?_, ?_⟩
        · have hv' := ((hr.visiblePath_append S').mp hv)
          refine (hw.visiblePath_append (e₀ :: S')).mpr ⟨hv'.1, ?_⟩
          exact Value.visibleAlong_cons.mpr ⟨v_a, hvchild, hv'.2⟩
        · have hc := hsubj hcond
          unfold Env.FksSubject at hc ⊢
          refine hc.imp id fun ⟨ho, hn⟩ => ⟨?_, hn⟩
          unfold Env.OutsideCurFrame at ho ⊢
          exact ho
        · have hπself : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := hnoext
          refine Env.InsideFoldedHidingChain.transport (hch _) (fun _ hi => ?_) hi
          rcases Env.InsideFoldedHiding.append_cases (T := S') hr hi with
            hi | ⟨a, e, S, r, hS', hra, hf⟩
          · exact ((hw.insideFoldedHiding_iff _ hπself).mpr hi).append (e₀ :: S')
          · subst hS'
            have hnva : Read nv (e₀ :: a) r :=
              Read.cons_iff.mpr ⟨v_a, (hchild _ _).mpr ⟨rfl, rfl⟩, hra⟩
            exact Env.InsideFoldedHiding.of_read (a := e₀ :: a) hnvr hnva hf
        · rintro (hl | hl | ⟨hh, hl | hl⟩)
          · exact .inl (Env.InsideFoldedNotHiding.unwrap hr hw hchild hvchild hl)
          · exact .inr (.inl (Env.InsideFoldedNotHidingHeld.unwrap hr hw hchild hvchild hl))
          · exact .inr (.inr ⟨(hHf _).mp hh,
              .inl (Env.RevealablePath.unwrap hr hw hchild hvchild hl)⟩)
          · exact .inr (.inr ⟨(hHf _).mp hh,
              .inr (Env.RevealablePathHeld.unwrap hr hw hchild hvchild hl)⟩)
    · cases S with
      | nil => exact absurd rfl hne
      | cons e S'' =>
          obtain ⟨w₀, rfl, hW', rfl⟩ := Write.cons_inv_mutBorrow hW
          rcases hcase with hvis | hbc
          · exfalso
            have hv' := hvisπ hvis
            rw [hπ] at hv'
            exact hnv ((hq.visiblePath_append _).mp hv').1
          · have hπ' : π = q ++ [PathElem.deref] ++ S'' := by
              rw [hπ, Path.append_cons_eq]
            have hq' : EnvRead Ω (q ++ [PathElem.deref]) w₀ :=
              hold.append (.derefMutBorrow rfl rfl (.base rfl rfl))
            have hne' := Path.not_strict_extends_of_prefix hπ hne
            exact ⟨q, w₀, hold, habove hπ' hq' hW' hbc,
              fun hv => hnv ((hw.visiblePath_iff q hne').mpr hv), hsubj hcond,
              Env.InsideFoldedHidingChain.transport (hch _) fun _ =>
                (hw.insideFoldedHiding_iff q hne').mpr,
              Env.FksLivePremise.envWrite_back hw hne' fun hm => hHeq ▸ hm⟩
  · intro q ℓ α₀ α τ_p_0 τ_p w hq hnv ho hh hαh
    rcases EnvWrite.read_cases hw hq with ⟨hd, hr₀⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne, old, hold, hW⟩
    · exact ⟨q, w, hr₀, rfl, fun hv => hnv ((hw.visiblePath_iff q (hqext hd)).mpr hv),
        (hout q).mp ho, by rwa [hHeq] at hh, by rwa [hHeq] at hαh⟩
    · rcases hnvread hS with he | ⟨S', rfl, hS'⟩
      · exact absurd he hnmb
      · have hrs : EnvRead Ω (π ++ S') (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
          obtain ⟨πp, πP⟩ := π
          exact hr.append hS'
        refine ⟨π ++ S', w, hrs, rfl, fun hv => hnv ?_, ?_, by rwa [hHeq] at hh,
          by rwa [hHeq] at hαh⟩
        · have hv' := ((hr.visiblePath_append S').mp hv)
          refine (hw.visiblePath_append (e₀ :: S')).mpr ⟨hv'.1, ?_⟩
          exact Value.visibleAlong_cons.mpr ⟨v_a, hvchild, hv'.2⟩
        · have ho' := (hout _).mp ho
          unfold Env.OutsideCurFrame at ho' ⊢
          exact ho'
    · cases S with
      | nil => exact absurd rfl hne
      | cons e S'' =>
          obtain ⟨w₀, rfl, hW', rfl⟩ := Write.cons_inv_mutBorrow hW
          rcases hcase with hvis | hbc
          · exfalso
            have hv' := hvisπ hvis
            rw [hπ] at hv'
            exact hnv ((hq.visiblePath_append _).mp hv').1
          · have hπ' : π = q ++ [PathElem.deref] ++ S'' := by
              rw [hπ, Path.append_cons_eq]
            have hq' : EnvRead Ω (q ++ [PathElem.deref]) w₀ :=
              hold.append (.derefMutBorrow rfl rfl (.base rfl rfl))
            have hne' := Path.not_strict_extends_of_prefix hπ hne
            exact ⟨q, w₀, hold, habove hπ' hq' hW' hbc,
              fun hv => hnv ((hw.visiblePath_iff q hne').mpr hv), (hout q).mp ho,
              by rwa [hHeq] at hh, by rwa [hHeq] at hαh⟩

/-! ### Pushes, wraps and drops on top of the stack -/

/-- **Dropping a value without hidden lifetimes from the top of the stack** keeps the held v2
    body (the FKS half of `Env.selfrefFields_consAnon_iff`, `.mp`). -/
theorem Env.FrozenKillStepsHeld2.of_consAnon {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {w : Value} {h : Nat} (hhid : w.hidden = [])
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ (h + 1) (Env.consAnon w Ω)) :
    Env.FrozenKillStepsHeld2 D Δ Γ h Ω := by
  have hH : (Env.consAnon w Ω).hidden = Ω.hidden := by
    rw [Env.hidden_consAnon, hhid, List.nil_append]
  have hA : ∀ p, p ∈ (Env.consAnon w Ω).anchors ↔ p ∈ Ω.anchors := fun p => by
    rw [Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hhid, List.nil_append]
  have hP : Env.prot Γ (Env.consAnon w Ω) = Env.prot Γ Ω := Env.prot_congr_perm rfl hA
  have hC : ∀ α₀, Env.chain (Env.consAnon w Ω) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm (fun x => by rw [hH]) hA
  refine hf.transport' (Env.hctx_consAnon_of_hidden_nil hhid).symm ?_ ?_
  · rintro ⟨k, P⟩ ℓ α₀ α τ_p_0 τ_p v hr hnv hcond
    refine ⟨⟨k + 1, P⟩, v, consAnon_envRead_succ.mpr hr, rfl,
      fun hv => hnv (Env.visiblePath_consAnon_succ.mp hv), ?_,
      fun hi => (Env.insideFoldedHidingChain_consAnon_succ (hC α₀)).mp hi, ?_⟩
    · unfold Env.FksSubject at hcond ⊢
      rwa [hP, hH, Env.outsideCurFrame_consAnon_succ]
    · rintro (hl | hl | ⟨hh, hl | hl⟩)
      · exact .inl (Env.insideFoldedNotHiding_consAnon_succ.mpr hl)
      · exact .inr (.inl (Env.insideFoldedNotHidingHeld_consAnon_succ.mpr hl))
      · exact .inr (.inr ⟨by rwa [hH], .inl (Env.revealablePath_consAnon_succ.mpr hl)⟩)
      · exact .inr (.inr ⟨by rwa [hH], .inr (Env.revealablePathHeld_consAnon_succ.mpr hl)⟩)
  · rintro ⟨k, P⟩ ℓ α₀ α τ_p_0 τ_p v hr hnv ho hh hαh
    exact ⟨⟨k + 1, P⟩, v, consAnon_envRead_succ.mpr hr, rfl,
      fun hv => hnv (Env.visiblePath_consAnon_succ.mp hv),
      Env.outsideCurFrame_consAnon_succ.mpr ho, by rwa [hH], by rwa [hH]⟩

/-- **Pushing a leaf** without hidden lifetimes that is not a mutable borrow (twin of
    `Env.selfrefFields_consAnon_leaf`). -/
theorem Env.FrozenKillStepsHeld2.consAnon_leaf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {w : Value} {h : Nat} (hleaf : ∀ e, w.childAt e = none)
    (hnmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {u : Value}, Value.mutBorrow ℓ α₀ α τ_p_0 τ_p u ≠ w)
    (hhid : w.hidden = []) (hf : Env.FrozenKillStepsHeld2 D Δ Γ h Ω) :
    Env.FrozenKillStepsHeld2 D Δ Γ (h + 1) (Env.consAnon w Ω) :=
  hf.consAnon_of_noMutBorrow hhid fun hr => hnmb (Read.leaf_eq hleaf hr)

/-- **Wrapping the top of the stack** in a value whose only, visible child it is (twin of
    `Env.selfrefFields_consAnon_wrap`). -/
theorem Env.FrozenKillStepsHeld2.consAnon_wrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v u : Value} {e : PathElem} {h : Nat}
    (hchild : ∀ e' c, u.childAt e' = some c ↔ e' = e ∧ c = v)
    (hvchild : u.visibleChildAt e = some v) (hfolds : u.folds = v.folds)
    (hmb : ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {w : Value}, u = .mutBorrow ℓ α₀ α τ_p_0 τ_p w → α₀ ∉ Ω.hidden ∧ α₀ ∉ v.hidden)
    (hnf : ∀ (Tau : String) (n : Nat) (αs : Option AdtHeader)
      (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
      (φ : Bool), u ≠ .adt Tau n false αs τs υs ηs ζ φ)
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ h (Env.consAnon v Ω)) :
    Env.FrozenKillStepsHeld2 D Δ Γ h (Env.consAnon u Ω) := by
  have hH : ∀ a, a ∈ (Env.consAnon u Ω).hidden ↔ a ∈ (Env.consAnon v Ω).hidden := by
    intro a
    simp only [Env.hidden_consAnon, Value.hidden_eq_folds u, Value.hidden_eq_folds v, hfolds]
  have hHf : ∀ a, a ∈ (Env.consAnon u Ω).hidden.toFinset ↔
      a ∈ (Env.consAnon v Ω).hidden.toFinset := fun a => by
    simp only [List.mem_toFinset, hH]
  have hW : Env.hctx Γ (Env.consAnon u Ω) = Env.hctx Γ (Env.consAnon v Ω) :=
    id (Env.hctx_eq_of_folds (by rw [Env.folds_consAnon, Env.folds_consAnon, hfolds]))
  have hu : ∀ {S : PathElems} {r : Value}, Read u S r →
      r = u ∨ ∃ S', S = e :: S' ∧ Read v S' r := by
    intro S r hS
    cases S with
    | nil => exact Or.inl (Read.det hS (.base rfl rfl))
    | cons e' S' =>
        obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hS
        obtain ⟨rfl, rfl⟩ := (hchild e' c).mp hc
        exact Or.inr ⟨S', rfl, hcS⟩
  have hA : ∀ p ∈ (Env.consAnon v Ω).anchors, p ∈ (Env.consAnon u Ω).anchors :=
    fun p hp => by simpa only [Env.anchors_consAnon, Value.anchorList, hfolds] using hp
  have hch := fun α₀ => Env.chain_mono (fun x hx => (hH x).mpr hx) hA α₀
  have hP := Env.prot_mono_of_anchors (Γ := Γ) subset_rfl hA
  refine hf.transport' hW ?_ ?_
  · intro π' ℓ α₀ α τ_p_0 τ_p w hr hnv hcond
    obtain ⟨k, P⟩ := π'
    cases k with
    | zero =>
        have hα : α₀ ∈ (Env.consAnon v Ω).hidden.toFinset \ Env.prot Γ (Env.consAnon v Ω) := by
          rcases hcond with hα | ⟨hout, -⟩
          · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hα
            exact Finset.mem_sdiff.mpr ⟨(hHf _).mp h1, fun hp => h2 (hP hp)⟩
          · exact absurd hout Env.not_outsideCurFrame_consAnon_zero
        rcases hu (consAnon_envRead_zero.mp hr) with he | ⟨S', hPS, hS'⟩
        · obtain ⟨h1, h2⟩ := hmb he.symm
          have hα' := List.mem_toFinset.mp (Finset.mem_sdiff.mp hα).1
          rw [Env.hidden_consAnon, List.mem_append] at hα'
          rcases hα' with hα' | hα'
          · exact absurd hα' h2
          · exact absurd hα' h1
        · subst hPS
          refine ⟨⟨0, S'⟩, w, consAnon_envRead_zero.mpr hS', rfl,
            Env.not_visiblePath_consAnon_zero, .inl hα,
            Env.InsideFoldedHidingChain.transport (hch _) fun _ =>
              Env.insideFoldedHiding_consAnon_wrap fun hQ =>
                Read.cons_iff.mpr ⟨v, (hchild _ _).mpr ⟨rfl, rfl⟩, hQ⟩, ?_⟩
          rintro (hl | hl | ⟨hh, hl | hl⟩)
          · exact absurd hl Env.not_insideFoldedNotHiding_consAnon_zero
          · obtain ⟨hpos, hal⟩ := Env.insideFoldedNotHidingHeld_consAnon_zero'.mp hl
            obtain ⟨c, hc, hcal⟩ := hal.of_cons hnf
            obtain ⟨-, rfl⟩ := (hchild _ _).mp (Value.childAt_of_upToFoldedChildAt hc)
            exact .inr (.inl (Env.insideFoldedNotHidingHeld_consAnon_zero'.mpr ⟨hpos, hcal⟩))
          · exact absurd hl Env.not_revealablePath_consAnon_zero
          · obtain ⟨x, hlt, hx, hR, hnV⟩ := hl
            simp only [Env.bindings_consAnon, List.getElem?_cons_zero, Option.some.injEq,
              Prod.mk.injEq] at hx
            obtain ⟨-, rfl⟩ := hx
            obtain ⟨c, hc, hcR⟩ := Value.revealableAlong_cons.mp hR
            obtain ⟨-, rfl⟩ := (hchild _ _).mp (Value.childAt_of_revealableChildAt hc)
            refine .inr (.inr ⟨(hHf _).mp hh, .inr ⟨c, hlt, by simp [Env.bindings_consAnon], hcR,
              fun hv => hnV (Value.visibleAlong_cons.mpr ⟨c, hvchild, hv⟩)⟩⟩)
    | succ k =>
        refine ⟨⟨k + 1, P⟩, w, consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr), rfl,
          fun hv => hnv (Env.visiblePath_consAnon_succ.mpr (Env.visiblePath_consAnon_succ.mp hv)),
          ?_, fun hi => Env.InsideFoldedHidingChain.transport (hch _) (fun _ hi =>
            Env.insideFoldedHiding_consAnon_succ.mpr
              (Env.insideFoldedHiding_consAnon_succ.mp hi)) hi, ?_⟩
        · rcases hcond with hc | ⟨ho, hn⟩
          · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hc
            exact .inl (Finset.mem_sdiff.mpr ⟨(hHf _).mp h1, fun hp => h2 (hP hp)⟩)
          · refine .inr ⟨Env.outsideCurFrame_consAnon_succ.mpr
              (Env.outsideCurFrame_consAnon_succ.mp ho), fun hm => hn ?_⟩
            rcases Finset.mem_union.mp hm with hm | hm
            · exact Finset.mem_union_left _ hm
            · exact Finset.mem_union_right _ ((hHf _).mpr hm)
        · have hb : ∀ {i : Nat}, (Env.consAnon v Ω).bindings[i + 1]? =
              (Env.consAnon u Ω).bindings[i + 1]? := by
            intro i
            simp [Env.bindings_consAnon]
          rintro (hl | hl | ⟨hh, hl | hl⟩)
          · exact .inl (Env.insideFoldedNotHiding_consAnon_succ.mpr
              (Env.insideFoldedNotHiding_consAnon_succ.mp hl))
          · exact .inr (.inl (hl.of_binding_eq hb))
          · exact .inr (.inr ⟨(hHf _).mp hh, .inl (Env.revealablePath_consAnon_succ.mpr
              (Env.revealablePath_consAnon_succ.mp hl))⟩)
          · exact .inr (.inr ⟨(hHf _).mp hh, .inr (hl.of_binding_eq hb)⟩)
  · intro π' ℓ α₀ α τ_p_0 τ_p w hr hnv ho hh hαh
    obtain ⟨k, P⟩ := π'
    cases k with
    | zero => exact absurd ho Env.not_outsideCurFrame_consAnon_zero
    | succ k =>
        exact ⟨⟨k + 1, P⟩, w, consAnon_envRead_succ.mpr (consAnon_envRead_succ.mp hr), rfl,
          fun hv => hnv (Env.visiblePath_consAnon_succ.mpr (Env.visiblePath_consAnon_succ.mp hv)),
          Env.outsideCurFrame_consAnon_succ.mpr (Env.outsideCurFrame_consAnon_succ.mp ho),
          fun hm => hh ((hHf _).mpr hm), fun hm => hαh ((hHf _).mpr hm)⟩

/-- **Boxing the top of the stack** (`Rv-New`; twin of `Env.selfrefFields_consAnon_box`). -/
theorem Env.FrozenKillStepsHeld2.consAnon_box {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v : Value} {h : Nat} (hf : Env.FrozenKillStepsHeld2 D Δ Γ h (Env.consAnon v Ω)) :
    Env.FrozenKillStepsHeld2 D Δ Γ h (Env.consAnon (.box v) Ω) := by
  refine hf.consAnon_wrap (u := .box v) (e := .deref) ?_ rfl rfl (fun he => by cases he)
    (fun _ _ _ _ _ _ _ _ he => by cases he)
  intro e c
  cases e with
  | deref => simp [Value.childAt, eq_comm]
  | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt]

/-- The held v2 body without held values from the v1 body and the two v2 deltas
    (`Env.FrozenKillStepsV2.of_v1`). -/
theorem Env.FrozenKillStepsHeld2.of_v1_zero {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (h : Env.FrozenKillStepsV1 D Δ Γ Ω)
    (hR : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
      α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
      Ω.RevealablePath π_b → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p)
    (hO : Env.FksOuter D Δ Γ Ω) : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω :=
  ⟨Env.FrozenKillStepsV2.of_v1 h hR hO, fun _ _ _ _ _ _ _ _ _ _ hl => by
    rcases hl with hl | ⟨-, hl⟩
    · exact absurd hl Env.not_insideFoldedNotHidingHeld_zero
    · exact absurd hl Env.not_revealablePathHeld_zero⟩

end BorrowCheck.LLBCA
