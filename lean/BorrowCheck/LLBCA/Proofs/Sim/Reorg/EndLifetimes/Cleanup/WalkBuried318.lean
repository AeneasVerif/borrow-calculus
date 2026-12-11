module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDWrite

/-!
# Burials across writes; the arm-(A) witness of a buried trigger (rounds m318I, m322B)

Plan items 2–3 of `reports/bc3-wI-m318.md` for the row `Env.ProgressOpen.candidateT_m206C`
(`reports/bc3-wB-m322.md`):
* (KEY) **a burial at `P` survives a write at `P` of a value holding no live reservation**
  (`Value.BelowBotD.write_noLiveRes_m318I`): the landing walk reads the written node only through
  `tyResLoan`'s `¬ HoldsLiveRes` guard (`Value.BelowBotD.write_at_m1w3` with the head condition
  `Value.HeadKeptTuD` discharged by `¬ nv.HoldsLiveRes`);
* its contrapositive, the existence half of arm (B): a burial broken by a write exposes a live
  reservation the written value holds (`Value.BelowBotD.write_breaks_m322B`), reached from the
  written node along a loan spine of shared / fake mutable loans and conditionals, every other
  path of the written value being comparable with it (`Value.HoldsLiveRes.head_m322B`); a borrow
  below the broken burial lies in that reservation's content (`Value.BelowBotD.broken_subject_m322B`);
* the arm-(A) witness: at an outer binding, a buried trigger's globally outermost landing witness
  (`Value.BelowBotD.outermostGlobal`) leaves every strict prefix of its `⊥` unburied
  (`Value.BelowBotD.outermost_strict_m322B`), and is anchored at a fold's field (the activated
  anchors put the trigger in activated content, `Value.TypeAnchor.fold_of_notArb_m322B`).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- (KEY, round m318I statement, proved round m322B) **A burial at `P` survives a write at `P` of
    a value holding no live reservation.** -/
theorem Value.BelowBotD.write_noLiveRes_m318I {root root' nv : Value} {P : PathElems}
    (h : root.BelowBotD D P) (hw : Write root P nv root') (hnl : ¬ nv.HoldsLiveRes) :
    root'.BelowBotD D P := by
  obtain ⟨n, hr⟩ := Write.read_source_tuD hw
  exact h.write_at_m1w3 hw hr (fun _ _ => hnl) hnl

/-- **A burial broken below a write exposes a live reservation of the written value** (the
    contrapositive of KEY, arm (B)'s existence half): if `P` is deep below `⊥` before a write at
    `P` and `P ++ S` is not after it, the written value holds a live reservation. -/
theorem Value.BelowBotD.write_breaks_m322B {root root' nv : Value} {P S : PathElems}
    (h : root.BelowBotD D P) (hw : Write root P nv root') (hnb : ¬ root'.BelowBotD D (P ++ S)) :
    nv.HoldsLiveRes := by
  by_contra hnl
  obtain ⟨Q, v, τ, S₁, S₂, A, hP, hanc, hst⟩ := h.write_noLiveRes_m318I hw hnl
  exact hnb ⟨Q, v, τ, S₁, S₂ ++ S, A, by rw [hP]; simp [List.append_assoc], hanc, hst⟩

/-- **The head live reservation of a holder** (fix T's chain): a value holding a live
    reservation reads a live reservation `RL(true)` along a loan spine `R` (shared loans, fake
    mutable loans, conditionals); every path it reads is a prefix or an extension of `R` (the
    chain nodes have one child each), and every node at a prefix of `R` holds a live reservation. -/
theorem Value.HoldsLiveRes.head_m322B : ∀ {v : Value}, v.HoldsLiveRes →
    ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
      (w : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
      (τs : List BC.Ty), Read v R (.resLoan true ℓ α₀ α τ_p w vis β₀ β τ_f τs) ∧
      v.LoanSpineAlong false R ∧ (∀ Z y, Read v Z y → Z <+: R ∨ R <+: Z) ∧
      ∀ Z y, Z <+: R → Read v Z y → y.HoldsLiveRes
  | .resLoan true ℓ α₀ α τ_p w vis β₀ β τ_f τs, _ =>
      ⟨[], ℓ, α₀, α, τ_p, w, vis, β₀, β, τ_f, τs, .base rfl rfl, trivial,
        fun _ _ _ => .inr List.nil_prefix, fun Z y hZR hZ => by
          obtain rfl := List.eq_nil_of_prefix_nil hZR
          obtain rfl := Read.det hZ (.base rfl rfl)
          trivial⟩
  | .shrLoan vis' ℓ' α' m, h => by
      obtain ⟨R, ℓ, α₀, α, τ_p, w, vis, β₀, β, τ_f, τs, hr, hs, hall, hch⟩ :=
        Value.HoldsLiveRes.head_m322B (v := m) h
      refine ⟨.loan :: R, ℓ, α₀, α, τ_p, w, vis, β₀, β, τ_f, τs, .shrLoan rfl rfl hr, hs,
        fun Z y hZ => ?_, fun Z y hZR hZ => ?_⟩
      · cases Z with
        | nil => exact .inl List.nil_prefix
        | cons e Z =>
            obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hZ
            cases e with
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                rcases hall Z y hrc with hp | hp
                · exact .inl (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
                · exact .inr (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
            | _ => simp [Value.childAt] at hc
      · cases Z with
        | nil =>
            obtain rfl := Read.det hZ (.base rfl rfl)
            exact h
        | cons e Z =>
            obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hZ
            obtain ⟨rfl, hZR'⟩ := List.cons_prefix_cons.mp hZR
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact hch Z y hZR' hrc
  | .fakeMutLoan α' m, h => by
      obtain ⟨R, ℓ, α₀, α, τ_p, w, vis, β₀, β, τ_f, τs, hr, hs, hall, hch⟩ :=
        Value.HoldsLiveRes.head_m322B (v := m) h
      refine ⟨.loan :: R, ℓ, α₀, α, τ_p, w, vis, β₀, β, τ_f, τs, .fakeMutLoan rfl rfl hr, hs,
        fun Z y hZ => ?_, fun Z y hZR hZ => ?_⟩
      · cases Z with
        | nil => exact .inl List.nil_prefix
        | cons e Z =>
            obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hZ
            cases e with
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                rcases hall Z y hrc with hp | hp
                · exact .inl (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
                · exact .inr (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
            | _ => simp [Value.childAt] at hc
      · cases Z with
        | nil =>
            obtain rfl := Read.det hZ (.base rfl rfl)
            exact h
        | cons e Z =>
            obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hZ
            obtain ⟨rfl, hZR'⟩ := List.cons_prefix_cons.mp hZR
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact hch Z y hZR' hrc
  | .ifThenElse s b m τ₀ τ', h => by
      obtain ⟨R, ℓ, α₀, α, τ_p, w, vis, β₀, β, τ_f, τs, hr, hs, hall, hch⟩ :=
        Value.HoldsLiveRes.head_m322B (v := m) h
      refine ⟨.ifThenElse :: R, ℓ, α₀, α, τ_p, w, vis, β₀, β, τ_f, τs, .ifThenElse rfl rfl hr, hs,
        fun Z y hZ => ?_, fun Z y hZR hZ => ?_⟩
      · cases Z with
        | nil => exact .inl List.nil_prefix
        | cons e Z =>
            obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hZ
            cases e with
            | ifThenElse =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                rcases hall Z y hrc with hp | hp
                · exact .inl (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
                · exact .inr (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
            | _ => simp [Value.childAt] at hc
      · cases Z with
        | nil =>
            obtain rfl := Read.det hZ (.base rfl rfl)
            exact h
        | cons e Z =>
            obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hZ
            obtain ⟨rfl, hZR'⟩ := List.cons_prefix_cons.mp hZR
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact hch Z y hZR' hrc

/-- **A subject below a broken burial lies in the content of the arrival's head live
    reservation** (arm (B)'s value-level existence, round m322B): if `P` is deep below `⊥` before
    a write of `nv` at `P`, and a mutable borrow read at `P ++ S` after it is not, then `nv` reads a
    live reservation at a loan-spine path `R` with `S = R ++ loan :: S'` — the reservation whose
    de-reservation (`leafRes`) the arm-(B) step would be. -/
theorem Value.BelowBotD.broken_subject_m322B {root root' nv : Value} {P S : PathElems}
    (h : root.BelowBotD D P) (hw : Write root P nv root') (hnb : ¬ root'.BelowBotD D (P ++ S))
    {ℓ' : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {τp0 τp : BC.Ty} {w' : Value}
    (hr : Read root' (P ++ S) (.mutBorrow ℓ' a₀ a τp0 τp w')) :
    ∃ (R S' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
      (w : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
      (τs : List BC.Ty), S = R ++ .loan :: S' ∧
      Read root' (P ++ R) (.resLoan true ℓ α₀ α τ_p w vis β₀ β τ_f τs) ∧
      nv.LoanSpineAlong false R := by
  obtain ⟨R, ℓ, α₀, α, τ_p, w, vis, β₀, β, τ_f, τs, hrR, hsp, hall, hch⟩ :=
    (h.write_breaks_m322B hw hnb).head_m322B
  have hrP : Read root' P nv := hw.readback
  obtain ⟨u, hu₁, hu₂⟩ := hr.split
  obtain rfl := Read.det hu₁ hrP
  rcases hall S _ hu₂ with ⟨T, rfl⟩ | ⟨T, rfl⟩
  · exact absurd (hch S _ (List.prefix_append S T) hu₂) (by simp [Value.HoldsLiveRes])
  · cases T with
    | nil =>
        rw [List.append_nil] at hu₂
        cases Read.det hu₂ hrR
    | cons e T =>
        obtain ⟨y, hy₁, hy₂⟩ := hu₂.split
        obtain rfl := Read.det hy₁ hrR
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hy₂
        cases e with
        | loan => exact ⟨R, T, ℓ, α₀, α, τ_p, w, vis, β₀, β, τ_f, τs, rfl, hrP.append hrR, hsp⟩
        | _ => simp [Value.childAt] at hc

/-- A loan spine through `P' ++ S` is one through `P'` (a copy of
    `Value.LoanSpineAlong.of_append_m295B`, whose file `Cleanup/WalkReveal295.lean` imports
    `Cleanup/PostWalkKit.lean`). -/
theorem Value.LoanSpineAlong.prefix_m322B {act : Bool} :
    ∀ {P' S : PathElems} {v : Value}, v.LoanSpineAlong act (P' ++ S) → v.LoanSpineAlong act P'
  | [], _, _, _ => trivial
  | e :: P', S, v, h => by
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              exact ⟨w, hw, Value.LoanSpineAlong.prefix_m322B hP⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact h.elim
      | box w =>
          cases e with
          | deref => exact Value.LoanSpineAlong.prefix_m322B (v := w) h
          | var | field | loan | cycle | bot | ifThenElse => exact h.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref => exact Value.LoanSpineAlong.prefix_m322B (v := w) h
          | var | field | loan | cycle | bot | ifThenElse => exact h.elim
      | adt T n cons hd τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hw, hP⟩ := h
                  exact ⟨w, hw, Value.LoanSpineAlong.prefix_m322B hP⟩
              | var | deref | loan | cycle | bot | ifThenElse => exact h.elim
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              exact ⟨w, hw, Value.LoanSpineAlong.prefix_m322B hP⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact h.elim
      | fakeMutLoan α w =>
          cases e with
          | loan => exact Value.LoanSpineAlong.prefix_m322B (v := w) h
          | var | deref | field | cycle | bot | ifThenElse => exact h.elim
      | shrLoan vis ℓ α w =>
          cases e with
          | loan => exact Value.LoanSpineAlong.prefix_m322B (v := w) h
          | var | deref | field | cycle | bot | ifThenElse => exact h.elim
      | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f ts =>
          cases res with
          | true =>
              cases e with
              | loan => exact Value.LoanSpineAlong.prefix_m322B (v := w) h
              | var | deref | field | cycle | bot | ifThenElse => exact h.elim
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim
      | ifThenElse s b w τ₀ τ =>
          cases e with
          | ifThenElse => exact Value.LoanSpineAlong.prefix_m322B (v := w) h
          | var | deref | field | loan | cycle | bot => exact h.elim
      | activatedResBorrow α τ_p β τ_f w =>
          cases e with
          | loan => exact ⟨h.1, Value.LoanSpineAlong.prefix_m322B (v := w) h.2⟩
          | var | deref | field | cycle | bot | ifThenElse => exact h.elim
      | activatedResLoan α τ_p τ_c β τ_f w =>
          cases e with
          | loan => exact ⟨h.1, Value.LoanSpineAlong.prefix_m322B (v := w) h.2⟩
          | var | deref | field | cycle | bot | ifThenElse => exact h.elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
      | bot | fnPtr => simp [Value.LoanSpineAlong] at h


/-- **The globally outermost witness leaves every strict prefix of its `⊥` unburied**: no strict
    prefix of `Q ++ S₁` (the `⊥` of `Value.BelowBotD.outermostGlobal` for a path `S`) is deep below
    `⊥` (a witness there would give a shorter `⊥` for `S`). -/
theorem Value.BelowBotD.outermost_strict_m322B {root : Value} {S Q S₁ S₂ : PathElems}
    (hS : S = Q ++ S₁ ++ S₂)
    (hmin : ∀ (Q' : PathElems) (v' : Value) (τ' : BC.Ty) (S₁' S₂' : PathElems) (A' : BC.Ty),
      S = Q' ++ S₁' ++ S₂' → root.TypeAnchor D Q' v' τ' →
      Value.StructAtD D true v' τ' S₁' (.bot A') →
      (Q ++ S₁).length ≤ (Q' ++ S₁').length ∧
        ((Q ++ S₁).length = (Q' ++ S₁').length → Q.length ≤ Q'.length))
    {L₁ Z : PathElems} (hL : Q ++ S₁ = L₁ ++ Z) (hZ : Z ≠ []) : ¬ root.BelowBotD D L₁ := by
  rintro ⟨Q', v', τ', S₁', S₂', A', hL₁, hanc, hst⟩
  have hS' : S = Q' ++ S₁' ++ (S₂' ++ Z ++ S₂) := by
    rw [hS, hL, hL₁]
    simp [List.append_assoc]
  have h₁ := (hmin Q' v' τ' S₁' (S₂' ++ Z ++ S₂) A' hS' hanc hst).1
  have h₂ := congrArg List.length hL
  have h₃ := congrArg List.length hL₁
  have h₄ : 0 < Z.length := List.length_pos_iff.mpr hZ
  simp only [List.length_append] at h₁ h₂ h₃
  omega

/-- **A typing anchor whose content contains a path outside activated content is a fold's
    field**: the activated anchors (`Value.TypeAnchor`'s second and third disjuncts) read an
    activated node at `Q₀` with the anchor at `Q₀ ++ loan :: _`. -/
theorem Value.TypeAnchor.fold_of_notArb_m322B {root v : Value} {Qa : PathElems} {τ : BC.Ty}
    (h : root.TypeAnchor D Qa v τ) {Z : PathElems} (hna : ¬ root.InArlArbContent (Qa ++ Z)) :
    ∃ (Q₀ : PathElems) (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime))
      (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
      (ζ : Option Lifetime) (φ : Bool) (T_d : BC.TypeDecl),
      Qa = Q₀ ++ [.field k] ∧ root.FoldedSpineAlong Q₀ ∧
      Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ D.HasTypeDecl T T_d ∧
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τ ∧ vs[k]? = some v := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hr₀, hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hr₀, -⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hr₀, -⟩
  · obtain ⟨u, h₁, h₂⟩ := hrQ.split
    obtain rfl := Read.det h₁ hr₀
    obtain ⟨c, hc, hcv⟩ := Read.cons_iff.mp h₂
    obtain rfl := Read.det hcv (.base rfl rfl)
    simp only [Value.childAt] at hc
    exact ⟨Q₀, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hsp, hr₀, hT, hτ, hc⟩
  · exact absurd ⟨Q₀, Z, _, by simp [List.append_assoc], hr₀, .inl ⟨α, τ_p, β, τ_f, c, rfl⟩⟩ hna
  · exact absurd ⟨Q₀, .loan :: Z, _, by simp [List.append_assoc], hr₀,
      .inr ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩⟩ hna

end BorrowCheck.LLBCA

end
