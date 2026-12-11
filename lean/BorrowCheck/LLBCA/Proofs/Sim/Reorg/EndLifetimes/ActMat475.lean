module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActDemote339

/-!
# ActMAT: materializing a shared loan above an activated reserved loan's content (round m475B)

`reports/bc3-wC-m474.md` (crate X2S, D-RES-W = ActMAT ; ActHIDE ; ActDEMOTE), `reports/bc3-wB-m475.md`.
In the named binding `i` of the CURRENT frame, the VISIBLE activated reserved LOAN `u` read at `Q`
gets its whole content `c` wrapped in a FRESH VISIBLE shared loan `SL(true, ℓ, ρ, c)` (LLBCα
Subtype-SharedLoan-Right under Subtype-ActivatedReservedLoan with the header kept; the new
content re-checks against `u`'s stored type, the premise). `u`'s BC view is its header, so the
binding's BC view is unchanged; the materialized lifetime `ρ` enters the LLBCα index of the
content (`Value.alphaAt`), which is what ActHIDE needs to hide a shared loan covered only by a
TYPE-LEVEL loan of BC's derivation (m438B's index gap). The step INSERTS a node: every position
below `Q ++ [loan]` moves one `loan` down. It is a cascade kind nonetheless (`Env.CascadePos`
holds across it): nothing below an activated reserved loan is visible or revealable, and the
content is inert for positions (`Value.MatInert_m475B`: no activated reserved loan, no hiding
fold). The stored future of `u` has no structural mutable-borrow image at a live borrow of the
content (`Value.ActMatNode_m475B`), so no dead-region subject is created.
Proof-side; no rule or invariant changes.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **`Subtype.congr_of_toBC_eq` with the leaf at one loan set** (round m475B: a copy of
    `Subtype.congr_of_toBC_eq_at_m109C`, `Cleanup/SubtypeAtLoanSet.lean`, which is downstream of
    the live cascade). -/
theorem Subtype.congr_of_toBC_eq_at_m475B (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (P : PathElems) {source old new target : Value} {Α : BC.LftSet} {Λ : Finset LoanId},
      source.FoldedSpineAlong P → Read source P old → Write source P new target →
      new.toBC = old.toBC → source.WellFormed D Δ Γ Α true → source.loanSet ⊆ Λ →
      Subtype D Δ Γ (Value.alphaAt Γ Α source P) Λ old new →
      Subtype D Δ Γ Α Λ source target
  | [], source, old, new, target, Α, Λ, _, hr, hw, _, _, _, hleaf => by
      obtain rfl : old = source := hr.det (.base rfl rfl)
      cases hw with
      | base hp ho => subst ho; simpa [Value.alphaAt] using hleaf
      | _ => simp_all
  | e :: P, source, old, new, target, Α, Λ, hP, hr, hw, hto, hwf, hΛ, hleaf => by
      cases source with
      | box v =>
          cases e with
          | deref =>
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.deref])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  exact .box rfl rfl (Subtype.congr_of_toBC_eq_at_m475B hD P hP hrc hin hto hwfc
                    ((Read.loanSet_subset (P := [.deref])
                      (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                    (by simpa [Value.alphaAt] using hleaf))
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
          cases e with
          | deref =>
              have hℓ : ℓ ∈ Λ := hΛ (by simp [Value.loanSet, Value.loans])
              have hins : insert ℓ Λ = Λ := Finset.insert_eq_of_mem hℓ
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.deref])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  have ih := Subtype.congr_of_toBC_eq_at_m475B hD P hP hrc hin hto hwfc
                    ((Read.loanSet_subset (P := [.deref])
                      (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                    (by simpa [Value.alphaAt] using hleaf)
                  refine .mutBorrow rfl rfl (BC.LftLe.reflOld rfl) (.reflOld rfl) ?_
                  rw [hins]
                  exact ih
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldTuple hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hc; subst hc
                  have hrv : Read (.tuple vs) [.field i] v :=
                    Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hv], .base rfl rfl⟩
                  have hwfc := hwf.read_at hrv
                  simp only [Value.alphaAt, hv] at hwfc
                  have ih := Subtype.congr_of_toBC_eq_at_m475B hD P hPv hrc hin hto hwfc
                    ((Read.loanSet_subset hrv).trans hΛ)
                    (by simpa [Value.alphaAt, hv] using hleaf)
                  exact .tuple rfl rfl (by simp) (fun j hj => subtype_set_fields hv hΛ ih j hj)
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | adt T n cons αs? τs vs ηs ζ φ =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldAdt hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hc; subst hc
                  have hrv : Read (.adt T n cons αs? τs vs ηs ζ φ) [.field i] v :=
                    Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hv], .base rfl rfl⟩
                  have hwfc := hwf.read_at hrv
                  simp only [Value.alphaAt, hv] at hwfc
                  have ih := Subtype.congr_of_toBC_eq_at_m475B hD P hPv hrc hin hto hwfc
                    ((Read.loanSet_subset hrv).trans hΛ)
                    (by simpa [Value.alphaAt, hv] using hleaf)
                  have hto' := hin.toBC_congr hrc hto
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
                  have hvi : vs[i] = v := (List.getElem?_eq_some_iff.mp hv).2
                  have hΛt : (Value.tuple vs).loanSet ⊆ Λ := by
                    simpa [Value.loanSet, Value.loans] using hΛ
                  have hfields := subtype_set_fields hv hΛt ih
                  obtain ⟨T_d, hT, hcons, hhdr, -, hn, hc1, hc2, -, -, hty, -, -⟩ := hwf
                  cases cons with
                  | true =>
                      obtain ⟨rfl, rfl, rfl⟩ := hc1 rfl
                      refine .adt rfl rfl hcons hcons rfl (fun j _ => BC.Compat.reflOld rfl)
                        (fun _ _ _ _ h => ?_) (fun h => absurd rfl h) (by simp) (by simp)
                        (fun h => absurd rfl h) (by simp) hfields (fun h => absurd h (by simp))
                      cases (hcons.mp rfl).symm.trans h
                  | false =>
                      cases αs? with
                      | none => simp at hcons
                      | some hdr =>
                      obtain ⟨αs, θ₀⟩ := hdr
                      refine .adt rfl rfl hcons hcons rfl (fun j _ => BC.Compat.reflOld rfl)
                        (fun _ _ _ _ h h' => ?_) (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp)
                        (fun h => absurd rfl h) (by simp) hfields
                        (fun _ => ⟨T_d, αs, θ₀, rfl, by simp, hT, (hhdr αs θ₀ rfl).1, hn,
                          (hc2 rfl).1, fieldsσ_of_fieldTypesExists fun τf hτf j hj hj' => ?_⟩)
                      · cases h; cases h'
                        exact ⟨rfl, .reflOld rfl⟩
                      · subst hτf
                        simp only [Bool.false_eq_true, if_false, Option.map_some,
                          Option.getD_some] at hty
                        have hj₀ : j < vs.length := by simpa using hj
                        by_cases hji : j = i
                        · subst hji
                          simp only [List.getElem_set_self, hto']
                          have h := hty trivial j hj₀ hj'
                          rw [hvi] at h
                          exact h
                        · simp only [List.getElem_set_ne (Ne.symm hji)]
                          exact hty trivial j hj₀ hj'
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldVariants hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hc; subst hc
                  have hrv : Read (.variants T n τs vs V) [.field i] v :=
                    Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hv], .base rfl rfl⟩
                  have hwfc := hwf.read_at hrv
                  simp only [Value.alphaAt, hv] at hwfc
                  have ih := Subtype.congr_of_toBC_eq_at_m475B hD P hPv hrc hin hto hwfc
                    ((Read.loanSet_subset hrv).trans hΛ)
                    (by simpa [Value.alphaAt, hv] using hleaf)
                  have hΛt : (Value.tuple vs).loanSet ⊆ Λ := by
                    simpa [Value.loanSet, Value.loans] using hΛ
                  obtain ⟨hVn, ⟨T_d, hT, -, hVwf, -⟩, -⟩ := hwf
                  exact Subtype.variants_same hT hVwf.toL hVn (by simp)
                    (subtype_set_fields hv hΛt ih)
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | fakeMutLoan a v =>
          cases e with
          | loan =>
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | fakeMutLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.loan])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  exact .fakeMutLoan rfl rfl (BC.LftLe.reflOld rfl)
                    (Subtype.congr_of_toBC_eq_at_m475B hD P hP hrc hin hto hwfc
                      ((Read.loanSet_subset (P := [.loan])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                      (by simpa [Value.alphaAt] using hleaf))
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | shrLoan vis ℓ a v =>
          cases e with
          | loan =>
              have hℓ : ℓ ∈ Λ := hΛ (by simp [Value.loanSet, Value.loans])
              have hins : insert ℓ Λ = Λ := Finset.insert_eq_of_mem hℓ
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | shrLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.loan])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  have ih := Subtype.congr_of_toBC_eq_at_m475B hD P hP hrc hin hto hwfc
                    ((Read.loanSet_subset (P := [.loan])
                      (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                    (by simpa [Value.alphaAt] using hleaf)
                  refine .shrLoan rfl rfl (BC.LftLe.reflOld rfl)
                    (fun h => (hwf.1 h).imp (fun h' => h'.2) fun ⟨γ, hγ, hle, _⟩ => ⟨γ, hγ, hle⟩)
                    ?_
                  rw [hins]
                  exact ih
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | resLoan res ℓ α₀ a τ_p v vis β₀ β τ_f τs =>
          cases res with
          | false =>
              cases e with
              | loan => simp [Value.FoldedSpineAlong] at hP
              | _ => simp [Value.FoldedSpineAlong] at hP
          | true =>
              cases e with
              | loan =>
                  have hℓ : ℓ ∈ Λ := hΛ (by simp [Value.loanSet, Value.loans])
                  have hins : insert ℓ Λ = Λ := Finset.insert_eq_of_mem hℓ
                  simp only [Value.FoldedSpineAlong] at hP
                  cases hw with
                  | resLoan hv hp ho hin =>
                      cases hv; cases hp; subst ho
                      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                      have hwfc := hwf.read_at (P := [.loan])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                      simp only [Value.alphaAt] at hwfc
                      have ih := Subtype.congr_of_toBC_eq_at_m475B hD P hP hrc hin hto hwfc
                        ((Read.loanSet_subset (P := [.loan])
                          (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                        (by simpa [Value.alphaAt] using hleaf)
                      obtain ⟨-, -, -, -, -, -, hseq, -, hvis, -⟩ := hwf
                      refine .resLoan rfl rfl (BC.LftLe.reflOld rfl) (BC.LftLe.reflOld rfl)
                        (.reflOld rfl) ?_ (List.prefix_refl _) hseq
                        (fun h => absurd h (by simp)) (fun h => absurd h (by simp))
                        (fun h => absurd h (by simp)) hvis
                      rw [hins]
                      exact ih
                  | _ => simp_all
              | _ => simp [Value.FoldedSpineAlong] at hP
      | activatedResLoan a τ_p τ_c β τ_f v =>
          cases e with
          | loan =>
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | activatedResLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.loan])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  have ih := Subtype.congr_of_toBC_eq_at_m475B hD P hP hrc hin hto hwfc
                    ((Read.loanSet_subset (P := [.loan])
                      (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                    (by simpa [Value.alphaAt] using hleaf)
                  obtain ⟨hdead, -, -, hty⟩ := hwf
                  refine .activatedResLoan rfl rfl (.reflOld rfl) hdead ih ?_
                  rw [hin.toBC_congr hrc hto]
                  exact hty
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | activatedResBorrow a τ_p β τ_f v =>
          cases e with
          | loan =>
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | activatedResBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.loan])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  have ih := Subtype.congr_of_toBC_eq_at_m475B hD P hP hrc hin hto hwfc
                    ((Read.loanSet_subset (P := [.loan])
                      (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                    (by simpa [Value.alphaAt] using hleaf)
                  obtain ⟨-, -, hty⟩ := hwf
                  refine .activatedResBorrow rfl rfl (.reflOld rfl) ih ?_
                  rw [hin.toBC_congr hrc hto]
                  exact hty
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | ifThenElse sy b v τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | ifThenElse hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.ifThenElse])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  exact .ifThenElse rfl rfl
                    (Subtype.congr_of_toBC_eq_at_m475B hD P hP hrc hin hto hwfc
                      ((Read.loanSet_subset (P := [.ifThenElse])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                      (by simpa [Value.alphaAt] using hleaf))
                    (.reflOld rfl)
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | _ => simp [Value.FoldedSpineAlong] at hP

/-! ### The step -/

/-- Proof-only (round m475B): **a content inert for positions**: no node of it is an activated
    reserved loan or a variable payload, and no ADT value of it hides a lifetime. -/
def Value.MatInert_m475B (c : Value) : Prop :=
  ∀ (R : PathElems) (y : Value), Read c R y →
    (∀ a τ_p τ_c β τ_f w, y ≠ .activatedResLoan a τ_p τ_c β τ_f w) ∧
    (∀ name w, y ≠ .var name w) ∧
    (∀ T k cons h τs vs ηs ζ φ, y = .adt T k cons h τs vs ηs ζ φ → ηs = [])

/-- Proof-only (round m475B): **the node of an ActMAT**: an activated reserved LOAN with content
    `c`, whose stored future has no structural mutable-borrow image at a path of a live mutable
    borrow of `c`. -/
def Value.ActMatNode_m475B (u c : Value) : Prop :=
  ∃ (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
    u = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c ∧
    ∀ (R : PathElems) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
      (b : Option Lifetime) (τ'_p τ'_c : BC.Ty),
      Read c R (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) →
      ¬ BC.Ty.StructAt τ_f (PathElems.toBCS R) (.mutBorrow b τ'_p τ'_c)

/-- Proof-only (round m475B): **ActMAT**. In the named binding `i` of the current frame, the
    visible activated reserved loan `u` read at `Q` along a folded spine (`Value.ActMatNode_m475B`)
    gets its content `c` wrapped in the fresh visible shared loan `SL(true, ℓ, ρ, c)`, `ρ` valid,
    the content inert for positions (`Value.MatInert_m475B`); the new content re-checks against
    `u`'s stored type at the node's index; (CF) at the written position. -/
def Env.ActMatStep_m475B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (u c : Value) (τ_s : BC.Ty)
    (ℓ : LoanId) (ρ : Option Lifetime),
    Ω.bindings[i]? = some (.named x, root) ∧ i < Ω.curFrame.bindings.length ∧
    root.FoldedSpineAlong Q ∧ root.VisibleAlong Q ∧ Read root Q u ∧
    Write root Q (u.actSet (.shrLoan true ℓ ρ c)) out ∧
    u.actStored = some τ_s ∧ u.childAt .loan = some c ∧ Value.ActMatNode_m475B u c ∧
    u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    ℓ ∉ Ω.loanSet ∧ BC.LftValid (Env.hctx Γ Ω) ρ ∧ c.MatInert_m475B ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (Value.shrLoan true ℓ ρ c).toBC τ_s ∧
    Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ [.loan]⟩ ∧
    Ω' = Ω.update i out

/-- The read and the write of an ActMAT at its position. -/
theorem Env.ActMatStep_m475B.pos_m475B {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.ActMatStep_m475B D Δ Γ i Ω Ω') :
    ∃ (x : String) (root out : Value) (Q : PathElems) (u c : Value) (τ_s : BC.Ty)
      (ℓ : LoanId) (ρ : Option Lifetime),
      Ω.bindings[i]? = some (.named x, root) ∧ i < Ω.curFrame.bindings.length ∧
      root.VisibleAlong Q ∧ Read root Q u ∧ Write root Q (u.actSet (.shrLoan true ℓ ρ c)) out ∧
      u.actStored = some τ_s ∧ u.childAt .loan = some c ∧ Value.ActMatNode_m475B u c ∧
      c.MatInert_m475B ∧
      Read root (Q ++ [.loan]) c ∧ Write root (Q ++ [.loan]) (.shrLoan true ℓ ρ c) out ∧
      Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ [.loan]⟩ ∧ Ω' = Ω.update i out := by
  obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, hi, -, hvQ, hrK, hwK, hs, hc, hnode, -, -, -,
    hin, -, hcf, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite (P := []) hrK hwK hs hc
    (.base rfl rfl) (.base rfl rfl)
  exact ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, hi, hvQ, hrK, hwK, hs, hc, hnode, hin, hrAll,
    hwAll, hcf, rfl⟩

/-- A shared loan's mutable borrows are its content's. -/
theorem Value.mutBorrowLinked_shrLoan_m475B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {vis : Bool} {ℓ : LoanId} {ρ : Option Lifetime} {c : Value}
    (h : c.MutBorrowLinked D Δ Γ Ω) : (Value.shrLoan vis ℓ ρ c).MutBorrowLinked D Δ Γ Ω := by
  intro Q ℓ' α_b₀ α_b τ_p_0 τ_p v_c hr
  cases Q with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e Q =>
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact h hdr
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- A shared loan's shared borrows are its content's. -/
theorem Value.sharedBorrowLinked_shrLoan_m475B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {vis : Bool} {ℓ : LoanId} {ρ : Option Lifetime} {c : Value}
    (h : c.SharedBorrowLinked D Δ Γ Ω) :
    (Value.shrLoan vis ℓ ρ c).SharedBorrowLinked D Δ Γ Ω := by
  intro Q ℓ' β₀ τ₀ β τ hr
  cases Q with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e Q =>
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact h hdr
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- **One ActMAT is a `Reorg-Subtype`** keeping the structural invariants and the BC view (as
    `Env.ActDemoteStep_m334I.reorg`, with the leaf Subtype-SharedLoan-Right at the actual loan
    set). -/
theorem Env.ActMatStep_m475B.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.ActMatStep_m475B D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, -, hQ, -, hrK, hwK, hs, hc, -, hwfK, hℓ, hρ,
    -, hre, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite (P := []) hrK hwK hs hc
    (.base rfl rfl) (.base rfl rfl)
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c := .base hl hrAll
  have hwff : c.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  have hcL : c.loanSet ⊆ Ω.loanSet := hrf.loanSet_subset
  -- the leaf: Subtype-SharedLoan-Right at the actual loan set
  have hsubf : Subtype D Δ Γh ΑK Ω.loanSet c (.shrLoan true ℓ ρ c) :=
    Subtype.shrLoanRight rfl rfl hℓ (fun h => hℓ (hcL h)) (fun h => by cases h)
      (by simp only [if_true]; exact .refl rfl)
  have hwff' : (Value.shrLoan true ℓ ρ c).WellFormed D Δ Γh ΑK :=
    ⟨fun hf => Bool.noConfusion hf, by
      simpa only [if_true] using hwff.mono_alpha (Finset.subset_insert ρ ΑK)⟩
  have hwfK' : (u.actSet (.shrLoan true ℓ ρ c)).WellFormed D Δ Γh ΑK :=
    Value.WellFormed.actSet hs hwfK hwff' hre
  have hto : (u.actSet (.shrLoan true ℓ ρ c)).toBC = u.toBC := Value.actStored_toBC hs _
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m475B hD Q hQ hrK hwK hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset (Subtype.actSet hs hc hwfK hsubf hre)
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll ⟨hρ, halRoot.read hrAll⟩
  have hrcE : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c := hrf
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwAll.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
      (Value.mutBorrowLinked_shrLoan_m475B (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwAll.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
      (Value.sharedBorrowLinked_shrLoan_m475B (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwAll.anchors_of_anchors hrAll
      ⟨fun h => by simpa only [Value.AnchorsDead] using h,
        fun h => by simpa only [Value.AnchorsContained] using h⟩))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs', Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- The materialized loan keeps the unreserved loans. -/
theorem Value.resKept_mat_m475B {ℓ : LoanId} {ρ : Option Lifetime} {c : Value} :
    c.ResKept (.shrLoan true ℓ ρ c) := by
  intro r hr
  simpa only [Value.resFalseLoans] using hr

/-- **ActMAT, retarget data** (a current-frame write: `Env.RetargetFacts.updateCur`). -/
theorem Env.RetargetFacts.actMatStep_m475B {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (h : Env.ActMatStep_m475B D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, hi, -, hrK, hwK, hs, hc, -, -, hrAll, hwAll, -,
    rfl⟩ := h.pos_m475B
  obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs (Value.shrLoan true ℓ ρ c)
  have hto' : out.toBC = root.toBC := Write.toBC_through hwAll hrK hctK
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll Value.resKept_mat_m475B
  exact ⟨hr, Env.RetargetFacts.updateCur hinv.hiddenWf hinv.outerRevealedCovered hget hi hb hh
    hto' hres, hto, ha⟩

/-- **ActMAT keeps the FKS-free part of `sim_inv`.** -/
theorem Env.ActMatStep_m475B.simInvariantCore {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (h : Env.ActMatStep_m475B D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.actMatStep_m475B hinv h
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

end BorrowCheck.LLBCA

end
