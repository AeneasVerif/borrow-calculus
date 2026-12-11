module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HeaderClosed
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DyingLoans

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # `Env.ArlDeadRegionProtIfHard`: the dead-region branch of the exit live walk (End side)

`reports/bc3-inv-run554.md` §6, `reports/bc3-w3-carry-run554.md` Checkpoint 2. At the relaxed End
of Eval-CallPtr-Body-Return (`Run.lean:554`), the exit live walk (`Env.exitLiveWalkNorm`'s
activated-reserved-loan branch) may meet a live violator `M` below a visible activated reserved
loan `u` of a named binding, whose image in `u`'s future type `τ_f` is a mutable-borrow region
dead in the run context. The root need not be endable there, so BC's `endable` does not give
`M`'s full form. The internal hypothesis `Env.ArlDeadRegionProtIfHard` (threaded like `hdying`,
`Env.DyingLoansIfHard`) says such an `M` has its hidden initial lifetime protected; the branch
then closes by `absurd` (`Env.ArlDeadRegionProtOn.absurd_arl`). This file is the End-side
infrastructure. The fact is threaded through the walk as the `arl` field of `Env.WalkViolator`
(`Env.exitLiveWalkNorm`, `Env.exitLiveWalkFrom`, `Env.exitLiveWalk`, `Env.ExitLiveCascade`) and
consumed by `Env.exitLiveWalk_arlDead`; every caller now passes it vacuously (`S = False`), the
dead-region case being closed from `endable` (`Env.arlFull_of_tie_endable_arlPath`) or left to the
residue `Env.exitLive_arlOther_TODO` (round 21; the walk no longer reads `arl_forms`).

* `Env.ArlDeadRegionProt K Ω`: the fact, in the run context `K`, at the named bindings of the
  current frame (env-level reads; pin path; image at a dead mutable-borrow region of `τ_f`).
* `Env.ArlDeadRegionProtIfHard D Δ K Ω`: the hypothesis, needed only under a non-endable root;
  `Endable.arlDeadRegionProtIfHard`: vacuous at a regular End.
* Carry: the post-phase wrap walk (`Env.ArlDeadRegionProtOn.wrapStable`) and the pins
  (`Env.ArlDeadRegionProtOn.pinStable`), by the generic write lemma `Env.ArlDeadRegionProtOn.of_write`.
  The carry across the phase (`ArlDeadRegionProt.endExit`) is retired (round 13): the walk's
  dead-region case is closed as above in every frame, so the callers pass this fact vacuously
  (`S = False`).
-/

/-- Proof-only: **a live mutable borrow at a pin path below a visible activated reserved loan of
    a named binding of the current frame, whose image in the loan's future type is a
    mutable-borrow region dead in `Γ^Ω` (`K`'s hidden extension), has its hidden initial lifetime
    protected in `K`**, at the bindings whose name satisfies `S`. The image is read structurally (`BC.Ty.StructAt τ_f (toBCS R)`, as in
    `Env.ActWrapStep.of_arlBot`). -/
def Env.ArlDeadRegionProtOn (S : String → Prop) (K : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (Q R : PathElems) (a : Option Lifetime)
    (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value) (ℓ : LoanId)
    (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (b : Option Lifetime)
    (τ'_p τ'_c : BC.Ty),
    i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) → S x →
    root.VisibleAlong Q → Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c) →
    Read root (Q ++ .loan :: .loan :: R) (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) →
    root.PinAlong (Q ++ .loan :: .loan :: R) →
    BC.Ty.StructAt τ_f (PathElems.toBCS R) (.mutBorrow b τ'_p τ'_c) →
    BC.LftDead (Env.hctx K Ω) b → α₀ ∈ Ω.hidden → α₀ ∈ Env.prot K Ω

/-- `Env.ArlDeadRegionProtOn` at every named binding of the current frame. -/
def Env.ArlDeadRegionProt (K : BC.LftCtx) (Ω : Env) : Prop :=
  Env.ArlDeadRegionProtOn (fun _ => True) K Ω

/-- Proof-only (`hadr`, `reports/bc3-inv-run554.md` §6): at the entry `Ω` of the lifetime-ending
    phase in `K = kill(Γ, Α)`, `Env.ArlDeadRegionProt K Ω`. Needed only when a named binding is not
    endable: at the fresh-lifetime End of Eval-CallPtr-Body-Return. -/
def Env.ArlDeadRegionProtIfHard (D : BC.DeclCtx) (Δ : TyVarCtx) (K : BC.LftCtx) (Ω : Env) :
    Prop :=
  (∃ (x : String) (v : Value), (BC.Binder.named x, v) ∈ Ω.curFrame.bindings ∧
    ¬ v.Endable D Δ K) →
  Env.ArlDeadRegionProt K Ω

/-- At a regular End every named root is endable, so `Env.ArlDeadRegionProtIfHard` is vacuous. -/
theorem Endable.arlDeadRegionProtIfHard {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Ω : Env} (h : Endable D Δ K Ω) : Env.ArlDeadRegionProtIfHard D Δ K Ω :=
  fun ⟨_, _, hm, hne⟩ => absurd (h hm) hne

/-- **The dead-region branch of the walk closes**: under the fact, the walk's violator (`M`
    unprotected, below a visible activated reserved loan of a named current-frame binding, at a
    dead region of its future type, in the shape of `Env.ActWrapStep.of_arlBot`) does not
    exist. -/
theorem Env.ArlDeadRegionProtOn.absurd_arl {S : String → Prop} {K : BC.LftCtx} {Ω : Env}
    (h : Env.ArlDeadRegionProtOn S K Ω) {i : Nat} {x : String} {root : Value} {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} {b : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hi : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hS : S x) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hrM : Read v R (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
    (hpa : root.PinAlong (Q ++ .loan :: .loan :: R))
    (hst : BC.Ty.StructAt τ_f (PathElems.toBCS R) (.mutBorrow b τ'_p τ'_c))
    (hb : BC.LftDead (Env.hctx K Ω) b) (hα₀ : α₀ ∈ Ω.hidden) (hα₀p : α₀ ∉ Env.prot K Ω) :
    False := by
  have hrc : Read (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)) (.loan :: .loan :: R)
      (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) :=
    Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, hrM⟩⟩
  exact hα₀p (h i x root Q R a τ_p₁ τ_c₁ β τ_f _ ℓ α₀ α τ_p_0 τ_p w b τ'_p τ'_c hi hget hS hvis hrK
    (hrK.append hrc) hpa hst hb hα₀)

/-! ### Writes -/

/-- A write through an activated reserved loan keeps its header. -/
theorem Write.cons_inv_activatedResLoan {old nv : Value} {e : PathElem} {S : PathElems}
    {a β : Option Lifetime} {τ_p₁ τ_c₁ τ_f : BC.Ty} {c' : Value}
    (h : Write old (e :: S) nv (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c')) :
    ∃ c, old = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c := by
  cases h with
  | activatedResLoan hv hP hout hinner =>
      subst hv
      injection hout with h1 h2 h3 h4 h5 h6
      subst h1 h2 h3 h4 h5
      exact ⟨_, rfl⟩
  | _ => simp_all

/-- **A pin path of the target not extending the write position is a pin path of the source.** -/
theorem Write.pinAlong_back {v nt v' : Value} {T : PathElems} (hw : Write v T nt v') :
    ∀ {S : PathElems}, v'.PinAlong S → (∀ U, S ≠ T ++ U) → v.PinAlong S := by
  induction hw with
  | base hP _ =>
      intro S _ hS
      subst hP
      exact absurd rfl (hS S)
  | var hv hP hout _ _ =>
      subst hv hP hout
      intro S hpa _
      cases S with
      | nil => trivial
      | cons e S => exact (hpa.not_none rfl).elim
  | derefBox hv hP hout _ ih =>
      subst hv hP hout
      intro S hpa hS
      cases S with
      | nil => trivial
      | cons e S =>
          cases e with
          | deref =>
              obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
              cases hc
              exact Value.pinAlong_cons.mpr ⟨_, rfl, ih hpc fun U hU => hS U (by rw [hU]; rfl)⟩
          | var | loan | cycle | bot | field _ | ifThenElse => exact (hpa.not_none rfl).elim
  | derefMutBorrow hv hP hout _ ih =>
      subst hv hP hout
      intro S hpa hS
      cases S with
      | nil => trivial
      | cons e S =>
          cases e with
          | deref =>
              obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
              cases hc
              exact Value.pinAlong_cons.mpr ⟨_, rfl, ih hpc fun U hU => hS U (by rw [hU]; rfl)⟩
          | var | loan | cycle | bot | field _ | ifThenElse => exact (hpa.not_none rfl).elim
  | cyclicMutBorrow hv hP hout _ _ =>
      subst hv hP hout
      intro S hpa _
      cases S with
      | nil => trivial
      | cons e S => exact (hpa.not_none rfl).elim
  | pinnedMutBorrow hv hP hout _ _ =>
      subst hv hP hout
      intro S hpa _
      cases S with
      | nil => trivial
      | cons e S => exact (hpa.not_none rfl).elim
  | virtualMutLoan hv hP hout _ _ =>
      subst hv hP hout
      intro S hpa _
      cases S with
      | nil => trivial
      | cons e S => exact (hpa.not_none rfl).elim
  | fakeMutLoan hv hP hout _ ih =>
      subst hv hP hout
      intro S hpa hS
      cases S with
      | nil => trivial
      | cons e S =>
          cases e with
          | loan =>
              obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
              cases hc
              exact Value.pinAlong_cons.mpr ⟨_, rfl, ih hpc fun U hU => hS U (by rw [hU]; rfl)⟩
          | var | deref | cycle | bot | field _ | ifThenElse => exact (hpa.not_none rfl).elim
  | bot hv hP hout _ _ | deadMutBorrow hv hP hout _ _ | deadShrBorrow hv hP hout _ _ =>
      subst hv hP hout
      intro S hpa _
      cases S with
      | nil => trivial
      | cons e S => exact (hpa.not_none rfl).elim
  | shrLoan hv hP hout _ ih =>
      subst hv hP hout
      intro S hpa hS
      cases S with
      | nil => trivial
      | cons e S =>
          cases e with
          | loan =>
              obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
              cases hc
              exact Value.pinAlong_cons.mpr ⟨_, rfl, ih hpc fun U hU => hS U (by rw [hU]; rfl)⟩
          | var | deref | cycle | bot | field _ | ifThenElse => exact (hpa.not_none rfl).elim
  | activatedResBorrow hv hP hout _ ih =>
      subst hv hP hout
      intro S hpa hS
      cases S with
      | nil => trivial
      | cons e S =>
          cases e with
          | loan =>
              obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
              cases hc
              exact Value.pinAlong_cons.mpr ⟨_, rfl, ih hpc fun U hU => hS U (by rw [hU]; rfl)⟩
          | var | deref | cycle | bot | field _ | ifThenElse => exact (hpa.not_none rfl).elim
  | @resLoan v₀ v_n out₀ v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ_f τs projs Pi hv hP hout _ ih =>
      subst hv hP hout
      intro S hpa hS
      cases S with
      | nil => trivial
      | cons e S =>
          cases res with
          | false => exact (hpa.not_none rfl).elim
          | true =>
              cases e with
              | loan =>
                  obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
                  cases hc
                  exact Value.pinAlong_cons.mpr
                    ⟨_, rfl, ih hpc fun U hU => hS U (by rw [hU]; rfl)⟩
              | var | deref | cycle | bot | field _ | ifThenElse => exact (hpa.not_none rfl).elim
  | activatedResLoan hv hP hout _ ih =>
      subst hv hP hout
      intro S hpa hS
      cases S with
      | nil => trivial
      | cons e S =>
          cases e with
          | loan =>
              obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
              cases hc
              exact Value.pinAlong_cons.mpr ⟨_, rfl, ih hpc fun U hU => hS U (by rw [hU]; rfl)⟩
          | var | deref | cycle | bot | field _ | ifThenElse => exact (hpa.not_none rfl).elim
  | cyclicResLoan hv hP hout _ _ =>
      subst hv hP hout
      intro S hpa _
      cases S with
      | nil => trivial
      | cons e S => exact (hpa.not_none rfl).elim
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      subst hv hP hout
      intro S hpa hS
      cases S with
      | nil => trivial
      | cons e S =>
          cases e with
          | field j =>
              obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
              simp only [Value.pinChildAt] at hc
              by_cases hj : j = i
              · subst hj
                rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hi).1] at hc
                cases hc
                exact Value.pinAlong_cons.mpr ⟨v_i, hi, ih hpc fun U hU => hS U (by rw [hU]; rfl)⟩
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hc
                exact Value.pinAlong_cons.mpr ⟨c, hc, hpc⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact (hpa.not_none rfl).elim
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout _ ih =>
      subst hv hP hout
      intro S hpa hS
      cases S with
      | nil => trivial
      | cons e S =>
          cases e with
          | field j =>
              obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
              simp only [Value.pinChildAt] at hc
              by_cases hj : j = f
              · subst hj
                rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hf).1] at hc
                cases hc
                exact Value.pinAlong_cons.mpr ⟨υ_f, hf, ih hpc fun U hU => hS U (by rw [hU]; rfl)⟩
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hc
                exact Value.pinAlong_cons.mpr ⟨c, hc, hpc⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact (hpa.not_none rfl).elim
  | @fieldVariants v₀ v_n out₀ υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      subst hv hP hout
      intro S hpa hS
      cases S with
      | nil => trivial
      | cons e S =>
          cases e with
          | field j =>
              obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
              simp only [Value.pinChildAt] at hc
              by_cases hj : j = f
              · subst hj
                rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hf).1] at hc
                cases hc
                exact Value.pinAlong_cons.mpr ⟨υ_f, hf, ih hpc fun U hU => hS U (by rw [hU]; rfl)⟩
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hc
                exact Value.pinAlong_cons.mpr ⟨c, hc, hpc⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact (hpa.not_none rfl).elim
  | ifThenElse hv hP hout _ ih =>
      subst hv hP hout
      intro S hpa hS
      cases S with
      | nil => trivial
      | cons e S =>
          cases e with
          | ifThenElse =>
              obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
              cases hc
              exact Value.pinAlong_cons.mpr ⟨_, rfl, ih hpc fun U hU => hS U (by rw [hU]; rfl)⟩
          | var | deref | loan | cycle | bot | field _ => exact (hpa.not_none rfl).elim

/-- **A write keeps the fact** when its new node is no mutable borrow nor activated reserved
    loan, is entered by no pin path, and the write keeps `Γ^Ω`, the hidden lifetimes and `prot`:
    a configuration of the target does not extend the write position (its borrow would read the
    new node, or its pin path would enter it), so the same position of the source reads an
    activated reserved loan with the same header and a mutable borrow with the same signature
    (`Write.read_back_nonext`), visible and on a pin path there too. -/
theorem Env.ArlDeadRegionProtOn.of_write {S : String → Prop} {K : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {old nt : Value} (h : Env.ArlDeadRegionProtOn S K Ω) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω')
    (hpin : ∀ e, nt.pinChildAt e = none)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hK : Env.hctx K Ω' = Env.hctx K Ω) (hhid : Ω'.hidden = Ω.hidden)
    (hP : Env.prot K Ω' = Env.prot K Ω) : Env.ArlDeadRegionProtOn S K Ω' := by
  intro i x root' Q R a τ_p₁ τ_c₁ β τ_f c ℓ α₀ α τ_p_0 τ_p w b τ'_p τ'_c hi hget hSx hvis hrK hrM
    hpa hst hb hh
  rw [hP]
  rw [hK] at hb
  rw [hhid] at hh
  obtain ⟨hl, hwr, hΩ⟩ := hw
  rename_i root₀ out
  subst hΩ
  obtain ⟨⟨b₀, r₀⟩, hget₀, hr₀e⟩ := Option.map_eq_some_iff.mp hl
  change r₀ = root₀ at hr₀e
  subst hr₀e
  have hlen := Env.curFrame_bindings_length_update Ω π.pos out
  rw [hlen] at hi
  have hbind := Env.bindings_update Ω π.pos out hget₀
  rw [hbind] at hget
  by_cases hpos : i = π.pos
  · subst hpos
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget₀).1] at hget
    simp only [Option.some.injEq, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    have hro : Read r₀ π.projs old := by
      cases hr with
      | base hl' hr' =>
          rw [hl] at hl'
          cases hl'
          exact hr'
    have hS : ∀ U, Q ++ .loan :: .loan :: R ≠ π.projs ++ U := by
      intro U hU
      cases U with
      | nil =>
          rw [hU, List.append_nil] at hrM
          exact hnmb _ _ _ _ _ _ (Read.det hwr.readback hrM)
      | cons e U =>
          rw [hU] at hpa
          exact (hpa.append_left hwr.readback).not_none (hpin e)
    have hQ : ∀ U, Q ≠ π.projs ++ U := fun U hU =>
      hS (U ++ .loan :: .loan :: R) (by rw [hU, List.append_assoc])
    obtain ⟨rK, hrK₀, hrelK⟩ := hwr.read_back_nonext hro hQ hrK
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, rK = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀ := by
      rcases hrelK with rfl | ⟨T, -, hwT, -⟩
      · exact ⟨c, rfl⟩
      · cases T with
        | nil =>
            have he := Read.det hwT.readback (.base rfl rfl)
            rw [he] at hpin
            exact absurd (hpin .loan) (by simp [Value.pinChildAt])
        | cons e T => exact Write.cons_inv_activatedResLoan hwT
    subst hc₀
    obtain ⟨rM, hrM₀, hrelM⟩ := hwr.read_back_nonext hro hS hrM
    obtain ⟨w₀, rfl, -⟩ := Value.WrapRel.mutBorrow_back
      (show Value.WrapRel nt old rM (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) from
        hrelM.imp_right fun ⟨T, _, hwT, hrT⟩ => ⟨T, hwT, hrT⟩) hnmb rfl
    exact h π.pos x r₀ Q R a τ_p₁ τ_c₁ β τ_f c₀ ℓ α₀ α τ_p_0 τ_p w₀ b τ'_p τ'_c hi hget₀ hSx
      ((hwr.visibleAlong_nonext hQ).mp hvis) hrK₀ hrM₀ (hwr.pinAlong_back hpa hS) hst hb hh
  · rw [List.getElem?_set_ne (Ne.symm hpos)] at hget
    exact h i x root' Q R a τ_p₁ τ_c₁ β τ_f c ℓ α₀ α τ_p_0 τ_p w b τ'_p τ'_c hi hget hSx hvis hrK
      hrM hpa hst hb hh

/-- A pin path to a node, then a pin path from it. -/
theorem Value.PinAlong.append_read {v w : Value} {S : PathElems} (hS : w.PinAlong S) :
    ∀ {Q : PathElems}, v.PinAlong Q → Read v Q w → v.PinAlong (Q ++ S)
  | [], hQ, hr => by
      cases hr.det (.base rfl rfl)
      exact hS
  | q :: Q, hQ, hr => by
      obtain ⟨c, hc, hp⟩ := Value.pinAlong_cons.mp hQ
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      rw [Value.pinChildAt_childAt hc] at hc'
      cases hc'
      exact Value.pinAlong_cons.mpr ⟨c, hc, Value.PinAlong.append_read hS hp hr'⟩

/-- **A write of a node with the children, visible children and pin children of the overwritten
    one keeps the fact**, when the new node is no live mutable borrow nor activated reserved loan,
    the old node lies at a pin path, and the write keeps `Γ^Ω`, the hidden lifetimes and `prot`
    (a NORM: a live borrow made dead in place). A configuration of the target reads, at each of its
    two positions, the node of the source or one written strictly below it, with the same head
    (`EnvWrite.keepPin_read_back`); visibility and pin paths cross the written node as the old
    one. -/
theorem Env.ArlDeadRegionProtOn.of_sameChildren {S : String → Prop} {K : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {root old nt : Value} (h : Env.ArlDeadRegionProtOn S K Ω)
    (hl : Ω.lookup π.pos = some root) (hm : Read root π.projs old) (hpa : root.PinAlong π.projs)
    (hw : EnvWrite Ω π nt Ω') (hc : ∀ e, old.childAt e = nt.childAt e)
    (hvc : ∀ e, nt.visibleChildAt e = old.visibleChildAt e)
    (hpc : ∀ e, nt.pinChildAt e = old.pinChildAt e)
    (hnmb : ∀ ℓ α₀ a τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hnarl : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hK : Env.hctx K Ω' = Env.hctx K Ω) (hhid : Ω'.hidden = Ω.hidden)
    (hP : Env.prot K Ω' = Env.prot K Ω) : Env.ArlDeadRegionProtOn S K Ω' := by
  intro i x root' Q R a τ_p₁ τ_c₁ β τ_f c ℓ α₀ α τ_p_0 τ_p w b τ'_p τ'_c hi hget hSx hvis hrK hrM
    hpa' hst hb hh
  rw [hP]
  rw [hK] at hb
  rw [hhid] at hh
  have hw₀ := hw
  obtain ⟨hl₀, hwr, hΩ⟩ := hw₀
  rename_i root₀ out
  obtain rfl : root₀ = root := Option.some.inj (hl₀.symm.trans hl)
  subst hΩ
  obtain ⟨⟨b₀, r₀⟩, hget₀, hr₀e⟩ := Option.map_eq_some_iff.mp hl
  change r₀ = root₀ at hr₀e
  subst hr₀e
  have hlen := Env.curFrame_bindings_length_update Ω π.pos out
  rw [hlen] at hi
  have hbind := Env.bindings_update Ω π.pos out hget₀
  have hget' := hget
  rw [hbind] at hget
  by_cases hpos : i = π.pos
  · subst hpos
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget₀).1] at hget
    simp only [Option.some.injEq, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    have hl' : (Ω.update π.pos out).lookup π.pos = some out := by simp [Env.lookup, hget']
    -- the activated reserved loan of the source
    obtain ⟨c₀, hrK₀⟩ : ∃ c₀, Read r₀ Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) := by
      rcases EnvWrite.keepPin_read_back hl hm hpa hw hc (ρ := ⟨π.pos, Q⟩) (.base hl' hrK) with
        ⟨-, he⟩ | hr₀ | ⟨e, S', y, -, -, hry, hwy, -⟩
      · exact absurd he.symm (hnarl _ _ _ _ _ _)
      · cases hr₀ with
        | base hl₂ hr₂ =>
            change Ω.lookup π.pos = _ at hl₂
            rw [hl] at hl₂
            cases hl₂
            exact ⟨c, hr₂⟩
      · obtain ⟨c₀, rfl⟩ := Write.cons_inv_activatedResLoan hwy
        cases hry with
        | base hl₂ hr₂ =>
            change Ω.lookup π.pos = _ at hl₂
            rw [hl] at hl₂
            cases hl₂
            exact ⟨c₀, hr₂⟩
    -- the mutable borrow of the source
    obtain ⟨w₀, hrM₀⟩ : ∃ w₀, Read r₀ (Q ++ .loan :: .loan :: R)
        (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w₀) := by
      rcases EnvWrite.keepPin_read_back hl hm hpa hw hc
          (ρ := ⟨π.pos, Q ++ .loan :: .loan :: R⟩) (.base hl' hrM) with
        ⟨-, he⟩ | hr₀ | ⟨e, S', y, -, -, hry, hwy, -⟩
      · exact absurd he.symm (hnmb _ _ _ _ _ _)
      · cases hr₀ with
        | base hl₂ hr₂ =>
            change Ω.lookup π.pos = _ at hl₂
            rw [hl] at hl₂
            cases hl₂
            exact ⟨w, hr₂⟩
      · obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwy
        cases hry with
        | base hl₂ hr₂ =>
            change Ω.lookup π.pos = _ at hl₂
            rw [hl] at hl₂
            cases hl₂
            exact ⟨w₀, hr₂⟩
    -- visibility of `Q`
    have hvis₀ : r₀.VisibleAlong Q := by
      by_cases hQ : ∃ (e : PathElem) (S' : PathElems), Q = π.projs ++ e :: S'
      · obtain ⟨e, S', rfl⟩ := hQ
        obtain ⟨hvπ, hvn⟩ := (Read.visibleAlong_append hwr.readback (e :: S')).mp hvis
        have hvπ₀ := (hwr.visibleAlong_iff π.projs fun e' S'' h' => by
          have := congrArg List.length h'
          simp at this).mp hvπ
        obtain ⟨d, hd, hdv⟩ := Value.visibleAlong_cons.mp hvn
        rw [hvc e] at hd
        exact (Read.visibleAlong_append hm (e :: S')).mpr
          ⟨hvπ₀, Value.visibleAlong_cons.mpr ⟨d, hd, hdv⟩⟩
      · exact (hwr.visibleAlong_iff Q fun e S' h' => hQ ⟨e, S', h'⟩).mp hvis
    -- the pin path
    have hpa₀ : r₀.PinAlong (Q ++ .loan :: .loan :: R) := by
      by_cases hext : ∃ T, Q ++ .loan :: .loan :: R = π.projs ++ T
      · obtain ⟨T, hT⟩ := hext
        rw [hT] at hpa' ⊢
        have hnt : nt.PinAlong T := hpa'.append_left hwr.readback
        have hold : old.PinAlong T := by
          cases T with
          | nil => trivial
          | cons e T =>
              obtain ⟨d, hd, hdp⟩ := Value.pinAlong_cons.mp hnt
              rw [hpc e] at hd
              exact Value.pinAlong_cons.mpr ⟨d, hd, hdp⟩
        exact Value.PinAlong.append_read hold hpa hm
      · exact hwr.pinAlong_back hpa' fun U hU => hext ⟨U, hU⟩
    exact h π.pos x r₀ Q R a τ_p₁ τ_c₁ β τ_f c₀ ℓ α₀ α τ_p_0 τ_p w₀ b τ'_p τ'_c hi hget₀ hSx
      hvis₀ hrK₀ hrM₀ hpa₀ hst hb hh
  · rw [List.getElem?_set_ne (Ne.symm hpos)] at hget
    exact h i x root' Q R a τ_p₁ τ_c₁ β τ_f c ℓ α₀ α τ_p_0 τ_p w b τ'_p τ'_c hi hget hSx hvis hrK
      hrM hpa' hst hb hh

/-- The fact is vacuous when no name satisfies the filter. -/
theorem Env.ArlDeadRegionProtOn.of_false {S : String → Prop} {K : BC.LftCtx} {Ω : Env}
    (hS : ∀ x, ¬ S x) : Env.ArlDeadRegionProtOn S K Ω :=
  fun _ x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSx => absurd hSx (hS x)

/-- **The fact is pin-stable** (Reorg-PinDeadMutableBorrow: the pinned borrow is entered by no pin
    path, and the pin keeps the hidden lifetimes and the anchor pairs). -/
theorem Env.ArlDeadRegionProtOn.pinStable (S : String → Prop) (Γ : BC.LftCtx) :
    Env.PinStable Γ (Env.ArlDeadRegionProtOn S Γ) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hm _ hw h
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hm
  have hhid : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hAn : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors :=
    hw.anchors_iff_of_folds hr (by simp [Value.folds])
  exact h.of_write hr hw (fun _ => rfl) (fun _ _ _ _ _ _ he => by cases he)
    (EnvWrite.hctx_eq hw hr (by simp [Value.folds])) hhid (Env.prot_congr_perm rfl hAn)

/-- A structural path splits: its prefix is structural, and so is its rest below the prefix's
    node. -/
theorem Value.StructAlong.split_fw : ∀ {P₁ P₂ : PathElems} {v y : Value},
    v.StructAlong (P₁ ++ P₂) → Read v P₁ y → v.StructAlong P₁ ∧ y.StructAlong P₂
  | [], _, _, _, hs, hr => by
      cases Read.det hr (.base rfl rfl)
      exact ⟨trivial, hs⟩
  | e :: P₁, P₂, v, y, hs, hr => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c', hc', hs'⟩ := hs
              simp only [Value.childAt] at hc
              rw [hc] at hc'
              cases hc'
              obtain ⟨h₁, h₂⟩ := Value.StructAlong.split_fw hs' hcr
              exact ⟨⟨c, hc, h₁⟩, h₂⟩
          | _ => exact (show False from hs).elim
      | box d =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact Value.StructAlong.split_fw (v := d) hs hcr
          | _ => exact (show False from hs).elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact Value.StructAlong.split_fw (v := d) hs hcr
          | _ => exact (show False from hs).elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c', hc', hs'⟩ := hs
                  simp only [Value.childAt] at hc
                  rw [hc] at hc'
                  cases hc'
                  obtain ⟨h₁, h₂⟩ := Value.StructAlong.split_fw hs' hcr
                  exact ⟨⟨c, hc, h₁⟩, h₂⟩
              | _ => exact (show False from hs).elim
          | false => cases e with | _ => exact (show False from hs).elim
      | _ => cases e with | _ => exact (show False from hs).elim


end BorrowCheck.LLBCA

end
