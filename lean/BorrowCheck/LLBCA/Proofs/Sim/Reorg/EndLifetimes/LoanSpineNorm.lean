module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.NormSpine
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LoanSpineCross
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActNorm

/-!
# The loan-spine NORM crossing for LLBCα contents (R27.12 F2, F7; R18.1, R18.2)

The LLBCα side of `BC.SubtypeTF.normPath` (`NormSpine.lean`). A NORM writes
`MB(ℓ, α₀, ∅, τ_p_0, τ_p, v)` over `MB(ℓ, α₀, some a, …)` at a loan-spine path `S` of a crossed
borrow's content `w` (`Value.LoanSpineAlong`). Its BC view is a NORM path of `w.toBC`
(`Write.toBC_normPath`), so the crossed borrow's stored form survives
(`Value.LoanSpineCrossFact.of_normSafe`) whenever no lifetime of its promise, nor of the crossed
promises and visible shared-loan regions of the spine, is above a live lifetime below `a`
(`BC.NormBad`), given `M`'s full form. In `Γ^Ω`, for a hidden unprotected `a` (the live-pass
targets), `BC.NormBad` lifetimes are hidden (`Env.normBad_hidden`): the crossing is harmless as
soon as those types name no hidden lifetime (`Value.LoanSpineCrossFact.of_hiddenFree`).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- The node condition of a NORM spine: a crossed mutable borrow's promise satisfies `S`, a
    visible shared loan's region satisfies `R`, and no reserved loan with a current is crossed
    (Subtype-ReservedLoan-Left reads its current through an arbitrary intermediate type). -/
def Value.NormNodeOK (S : BC.Ty → Prop) (R : Option Lifetime → Prop) : Value → Prop
  | .mutBorrow _ _ _ _ τ_p _ => S τ_p
  | .shrLoan true _ β _ => R β
  | .resLoan true _ _ _ _ _ _ _ _ _ _ => False
  | _ => True

/-- Every node strictly above the end of `P` satisfies the node condition. -/
def Value.NormSpineOK (S : BC.Ty → Prop) (R : Option Lifetime → Prop) (source : Value)
    (P : PathElems) : Prop :=
  ∀ P₁ P₂ x, P = P₁ ++ P₂ → P₂ ≠ [] → Read source P₁ x → x.NormNodeOK S R

theorem Value.NormSpineOK.root {S : BC.Ty → Prop} {R : Option Lifetime → Prop}
    {source : Value} {e : PathElem} {P : PathElems} (h : source.NormSpineOK S R (e :: P)) :
    source.NormNodeOK S R :=
  h [] (e :: P) source rfl (by simp) (.base rfl rfl)

theorem Value.NormSpineOK.child {S : BC.Ty → Prop} {R : Option Lifetime → Prop}
    {source c : Value} {e : PathElem} {P : PathElems} (h : source.NormSpineOK S R (e :: P))
    (hc : source.childAt e = some c) : c.NormSpineOK S R P :=
  fun P₁ P₂ x hP hne hr =>
    h (e :: P₁) P₂ x (by rw [hP]; rfl) hne (Read.cons_iff.mpr ⟨c, hc, hr⟩)

theorem Value.NormSpineOK.of_read {S : BC.Ty → Prop} {R : Option Lifetime → Prop}
    {source x : Value} {P₁ P₂ : PathElems} (h : source.NormSpineOK S R (P₁ ++ P₂))
    (hr : Read source P₁ x) : x.NormSpineOK S R P₂ :=
  fun Q₁ Q₂ y hP hne hy => h (P₁ ++ Q₁) Q₂ y (by rw [hP, List.append_assoc]) hne (hr.append hy)

/-- **The BC view of a NORM along a loan spine is a NORM path** (`BC.Ty.NormPath`): hidden
    shared loans are transparent, activated reserved nodes keep the view. -/
theorem Write.toBC_normPath {S : BC.Ty → Prop} {R : Option Lifetime → Prop} {act : Bool}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τp : BC.Ty} {v : Value} :
    ∀ (P : PathElems) {source target : Value},
      source.LoanSpineAlong act P → source.NormSpineOK S R P →
      Read source P (.mutBorrow ℓ α₀ (some a) τ_p_0 τp v) →
      Write source P (.mutBorrow ℓ α₀ none τ_p_0 τp v) target →
      BC.Ty.NormPath S R a τp v.toBC source.toBC target.toBC
  | [], source, target, _, _, hr, hw => by
      obtain rfl := hr.det (.base rfl rfl)
      cases hw with
      | base hp ho =>
          subst ho
          simp only [Value.toBC]
          exact .here
      | _ => simp_all
  | e :: P, source, target, hP, hok, hr, hw => by
      have hroot := hok.root
      cases source with
      | box w =>
          cases e with
          | deref =>
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC]
                  exact .box (Write.toBC_normPath P hP (hok.child rfl) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | mutBorrow ℓ' α₀' α' τ0' τ' w =>
          cases e with
          | deref =>
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC]
                  exact .mutBorrow hroot (Write.toBC_normPath P hP (hok.child rfl) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | fakeMutLoan α w =>
          cases e with
          | loan =>
              cases hw with
              | fakeMutLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC]
                  exact .mutLoan (Write.toBC_normPath P hP (hok.child rfl) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | shrLoan vis ℓ' β w =>
          cases e with
          | loan =>
              cases hw with
              | shrLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  cases vis with
                  | true =>
                      simp only [Value.toBC]
                      exact .shrLoan hroot (Write.toBC_normPath P hP (hok.child rfl) hrc hin)
                  | false =>
                      simp only [Value.toBC]
                      exact Write.toBC_normPath P hP (hok.child rfl) hrc hin
              | _ => simp_all
          | _ => exact hP.elim
      | resLoan res ℓ' α₀' α' τ_p' w vis β₀ β τ_f τs =>
          cases res with
          | true => exact hroot.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | ifThenElse s b w τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              cases hw with
              | ifThenElse hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  cases b with
                  | true =>
                      simp only [Value.toBC, if_true]
                      exact .iteLeft (Write.toBC_normPath P hP (hok.child rfl) hrc hin)
                  | false =>
                      simp only [Value.toBC, Bool.false_eq_true, if_false]
                      exact .iteRight (Write.toBC_normPath P hP (hok.child rfl) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hv, hPv⟩ := hP
              cases hw with
              | fieldTuple hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC, List.map_set]
                  exact .tuple (by simp [hv])
                    (Write.toBC_normPath P hPv (hok.child (by simp [Value.childAt, hv])) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | adt T n cons αs? τs vs ηs ζ φ =>
          cases cons with
          | false =>
              cases e with
              | _ => exact hP.elim
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hv, hPv⟩ := hP
                  cases hw with
                  | fieldAdt hvs hget hp ho hin =>
                      cases hvs; cases hp; subst ho
                      rw [hv] at hget; cases hget
                      obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                      simp only [Value.toBC, List.map_set]
                      exact .cons (by simp [hv])
                        (Write.toBC_normPath P hPv (hok.child (by simp [Value.childAt, hv])) hrc
                          hin)
                  | _ => simp_all
              | _ => exact hP.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨w, hv, hPv⟩ := hP
              cases hw with
              | fieldVariants hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                  have ih := Write.toBC_normPath P hPv (hok.child (by simp [Value.childAt, hv]))
                    hrc hin
                  simp only [Value.toBC, List.map_set]
                  /- round m639A: the present variant `n` is in the BC view when `n < V.length`;
                     otherwise the view drops it and the write is invisible -/
                  by_cases hn : n < V.length
                  · have h := BC.Ty.NormPath.variants (T := T) (τs := τs) (k := i)
                      (BC.Variants.lookup_set_self (x := some (vs.map Value.toBC)) hn)
                      (by simp [hv]) ih
                    rwa [List.set_set] at h
                  · rw [List.set_eq_of_length_le (by omega), List.set_eq_of_length_le (by omega)]
                    exact .keep
              | _ => simp_all
          | _ => exact hP.elim
      | activatedResBorrow α τ_p β τ_f w =>
          cases e with
          | loan =>
              cases hw with
              | activatedResBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  simp only [Value.toBC]
                  exact .keep
              | _ => simp_all
          | _ => exact hP.elim
      | activatedResLoan α τ_p τ_c β τ_f w =>
          cases e with
          | loan =>
              cases hw with
              | activatedResLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  simp only [Value.toBC]
                  exact .keep
              | _ => simp_all
          | _ => exact hP.elim
      | _ =>
          cases e with
          | _ => exact hP.elim


/-- **The crossing fact of a NORM along a loan spine** (R27.12 F2): a crossed borrow's stored
    form `Θ ⊢ w : τ` survives the NORM of `M = MB(…, some a, …, τ_p, v)` at the loan-spine path
    `S` of `w`, when the crossed promise `τ` and the spine's crossed promises and visible
    shared-loan regions name no lifetime above a live lifetime below `a` in `Θ`, given `M`'s full
    form `Θ ⊢ v : τ_p`. Covers shared, fake and activated nodes, conditionals, Subtype-Bot and
    Subtype-MutableLoan-RightForget on the way (`BC.SubtypeTF.normPath`). -/
theorem Value.LoanSpineCrossFact.of_normSafe {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) {Θ₀ Θ : LftCtx} (hΘ : BC.CtxBelow Θ₀ Θ) {w : Value} {S : PathElems}
    {τ : BC.Ty} {act : Bool} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τp : BC.Ty} {v : Value}
    (hwfσ : w.toBC.WellFormed D Δ.toBC) (hS : w.LoanSpineAlong act S)
    (hok : w.NormSpineOK (BC.NormTgtOK Θ₀ a) (fun β => ¬ BC.NormBad Θ₀ a β) S)
    (hr : Read w S (.mutBorrow ℓ α₀ (some a) τ_p_0 τp v))
    (hfull : HasType D Δ Θ₀ ∅ v τp) (hτp : τp.WellFormed D Δ.toBC)
    (hτ : BC.NormTgtOK Θ₀ a τ) :
    Value.LoanSpineCrossFact D Δ Θ w S (.mutBorrow ℓ α₀ none τ_p_0 τp v) τ :=
  fun _ hw h => (BC.SubtypeTF.normPath hD hfull hτp (Write.toBC_normPath S hS hok hr hw) hwfσ hΘ
    BC.NormIdxOK.empty hτ (h.toTransFree hD hwfσ)).toSubtype

/-- In `Γ^Ω`, a hidden lifetime is below hidden lifetimes only (anchor pairs end hidden; the
    constraints of `Γ` name no hidden lifetime, `hidden_wf`). -/
theorem Env.hidden_le_hidden {Γ : LftCtx} {Ω : Env} {x : Lifetime} {z : Option Lifetime}
    (hhw : Env.HiddenWf Γ Ω) (hx : x ∈ Ω.hidden) (hle : BC.LftLe (Env.hctx Γ Ω) (some x) z) :
    ∃ y, z = some y ∧ y ∈ Ω.hidden := by
  have hnh : ∀ ζ ∈ Γ.lifetimes, ζ ∉ Ω.hidden := fun ζ hζ hh => by
    have h' : ζ ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, hζ⟩
    rw [hhw.2.1] at h'
    simp at h'
  have key : ∀ {a b : Option Lifetime}, BC.LftLe (Env.hctx Γ Ω) a b →
      ∀ ζ, a = some ζ → ζ ∈ Ω.hidden → ∃ η, b = some η ∧ η ∈ Ω.hidden := by
    intro a b h
    induction h with
    | refl he =>
        intro ζ hζ hζh
        exact ⟨ζ, he ▸ hζ, hζh⟩
    | @assum c₁ c₂ hc =>
        intro ζ hζ hζh
        cases hζ
        rcases Finset.mem_union.mp hc with hc | hc
        · exact absurd hζh (hnh _ (Finset.mem_union_left _ (Γ.liveValid _ hc).1))
        · simp only [Env.hctxAnchors, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hc
          obtain ⟨⟨p, hp, hpe⟩, -⟩ := hc
          have hanc : (c₁, c₂) ∈ Ω.anchors := by
            have := (List.mem_filter.mp hp).1
            cases hpe
            exact this
          exact ⟨c₂, rfl, Env.mem_hidden_of_mem_anchors hanc⟩
    | trans _ _ ih₁ ih₂ =>
        intro ζ hζ hζh
        obtain ⟨η, hη, hηh⟩ := ih₁ ζ hζ hζh
        exact ih₂ η hη hηh
    | deadLe hd =>
        intro ζ hζ hζh
        subst hζ
        cases hd with
        | emptyDead hα_eq => cases hα_eq
        | dead hα_eq hn => cases hα_eq; exact absurd ((Env.hctx_live_mem_iff Γ Ω ζ).mpr (.inr hζh)) hn
  exact key hle x rfl hx

/-- **R18.2 / R24.3 in `Γ^Ω`** (item 1): for a hidden unprotected view `a` (the live-pass and
    ActNorm targets), every `BC.NormBad` lifetime is hidden. A live lifetime below `a` is hidden
    (`Env.liveLe_hidden_cases`: not dead, `a` not protected), and so is everything above it
    (`Env.hidden_le_hidden`). -/
theorem Env.normBad_hidden {Γ : LftCtx} {Ω : Env} {a : Lifetime} (hhw : Env.HiddenWf Γ Ω)
    (ha : a ∈ Ω.hidden) (hap : a ∉ Env.prot Γ Ω) {μ : Option Lifetime}
    (hbad : BC.NormBad (Env.hctx Γ Ω) a μ) : ∃ z, μ = some z ∧ z ∈ Ω.hidden := by
  obtain ⟨γ, hγ, hγa, hγμ⟩ := hbad
  rcases Env.liveLe_hidden_cases hhw ha hγa with hd | hp | ⟨ζ, hζ, hζh, -⟩
  · cases hd with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq hn => cases hα_eq; exact absurd hγ hn
  · exact absurd hp hap
  · cases hζ
    exact Env.hidden_le_hidden hhw hζh hγμ

/-- A type naming no hidden lifetime is safe for a hidden unprotected view. -/
theorem BC.NormTgtOK.of_hiddenFree {Γ : LftCtx} {Ω : Env} {a : Lifetime} (hhw : Env.HiddenWf Γ Ω)
    (ha : a ∈ Ω.hidden) (hap : a ∉ Env.prot Γ Ω) {τ : BC.Ty}
    (hτ : ∀ x ∈ τ.lifetimes, x ∉ Ω.hidden) : BC.NormTgtOK (Env.hctx Γ Ω) a τ := by
  intro x hx hbad
  obtain ⟨z, hz, hzh⟩ := Env.normBad_hidden hhw ha hap hbad
  simp only [Option.some.injEq] at hz
  subst hz
  exact hτ _ hx hzh

/-- **The hidden-region residue, closed relative to a hidden-free crossing** (R27.12 F2, item 1):
    for a hidden unprotected view `a`, the crossing is harmless in every clause context below
    `Γ^Ω` (its kills, `thaw(Γ)^Ω`: `BC.CtxBelow`) when the crossed promise, the spine's crossed
    promises and its visible shared-loan regions name no hidden lifetime. -/
theorem Value.LoanSpineCrossFact.of_hiddenFree {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) {Γ : LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {Θ : LftCtx}
    (hΘ : BC.CtxBelow (Env.hctx Γ Ω) Θ) {w : Value}
    {S : PathElems} {τ : BC.Ty} {act : Bool} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τp : BC.Ty} {v : Value} (ha : a ∈ Ω.hidden) (hap : a ∉ Env.prot Γ Ω)
    (hwfσ : w.toBC.WellFormed D Δ.toBC) (hS : w.LoanSpineAlong act S)
    (hok : w.NormSpineOK (fun τ' => ∀ x ∈ τ'.lifetimes, x ∉ Ω.hidden)
      (fun β => ∀ x, β = some x → x ∉ Ω.hidden) S)
    (hr : Read w S (.mutBorrow ℓ α₀ (some a) τ_p_0 τp v))
    (hfull : HasType D Δ (Env.hctx Γ Ω) ∅ v τp) (hτp : τp.WellFormed D Δ.toBC)
    (hτ : ∀ x ∈ τ.lifetimes, x ∉ Ω.hidden) :
    Value.LoanSpineCrossFact D Δ Θ w S (.mutBorrow ℓ α₀ none τ_p_0 τp v) τ := by
  refine Value.LoanSpineCrossFact.of_normSafe hD hΘ hwfσ hS ?_ hr hfull hτp
    (BC.NormTgtOK.of_hiddenFree hhw ha hap hτ)
  intro P₁ P₂ x hP hne hrx
  have h := hok P₁ P₂ x hP hne hrx
  unfold Value.NormNodeOK at h ⊢
  split
  · exact BC.NormTgtOK.of_hiddenFree hhw ha hap h
  · intro hbad
    obtain ⟨z, hz, hzh⟩ := Env.normBad_hidden hhw ha hap hbad
    exact h z hz hzh
  · exact h
  · trivial


/-- **Every crossing of a loan-spine NORM at a hidden unprotected view** (NORM at depth, and
    `Env.ActNormStep` inside an activated content; R18.2, R24.3), in the plug-in form
    `Value.LoanSpineCrossTracked`: every crossed borrow keeps its form in each of its clause
    contexts below `Γ^Ω`, when the spine's crossed promises and visible shared-loan regions name
    no hidden lifetime. -/
theorem Value.LoanSpineCrossTracked.of_hiddenFree {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) {Γ : LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {f : Value}
    {P : PathElems} {act : Bool} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τp : BC.Ty} {v : Value}
    (ha : a ∈ Ω.hidden) (hap : a ∉ Env.prot Γ Ω) (hP : f.LoanSpineAlong act P)
    (hok : f.NormSpineOK (fun τ' => ∀ x ∈ τ'.lifetimes, x ∉ Ω.hidden)
      (fun β => ∀ x, β = some x → x ∉ Ω.hidden) P)
    (hr : Read f P (.mutBorrow ℓ α₀ (some a) τ_p_0 τp v))
    (hwf : ∀ P₁ ℓ' α₀' α' τ0' τ' w, Read f P₁ (.mutBorrow ℓ' α₀' α' τ0' τ' w) →
      w.toBC.WellFormed D Δ.toBC)
    (hfull : HasType D Δ (Env.hctx Γ Ω) ∅ v τp) (hτp : τp.WellFormed D Δ.toBC)
    {Sel : PathElems → Lifetime → Option Lifetime → Prop}
    {Θs : Lifetime → Option Lifetime → LftCtx → Prop}
    (hΘs : ∀ α₀' α' Θ, Θs α₀' α' Θ → BC.CtxBelow (Env.hctx Γ Ω) Θ) :
    Value.LoanSpineCrossTracked D Δ Sel Θs f P (.mutBorrow ℓ α₀ none τ_p_0 τp v) := by
  intro P₁ P₂ ℓ' α₀' α' τ0' τ' w hPe hr₁ _ Θ hΘ
  subst hPe
  have hnode : (Value.mutBorrow ℓ' α₀' α' τ0' τ' w).NormNodeOK
      (fun τ' => ∀ x ∈ τ'.lifetimes, x ∉ Ω.hidden) (fun β => ∀ x, β = some x → x ∉ Ω.hidden) :=
    hok P₁ (.deref :: P₂) _ rfl (by simp) hr₁
  simp only [Value.NormNodeOK] at hnode
  have hrw : Read f (P₁ ++ [.deref]) w :=
    hr₁.append (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩)
  have hP' : f.LoanSpineAlong act ((P₁ ++ [.deref]) ++ P₂) := by simpa using hP
  have hok' : f.NormSpineOK (fun τ' => ∀ x ∈ τ'.lifetimes, x ∉ Ω.hidden)
      (fun β => ∀ x, β = some x → x ∉ Ω.hidden) ((P₁ ++ [.deref]) ++ P₂) := by simpa using hok
  have hr' : Read f ((P₁ ++ [.deref]) ++ P₂) (.mutBorrow ℓ α₀ (some a) τ_p_0 τp v) := by
    simpa using hr
  obtain ⟨y, hy, hyr⟩ := Read.split hr'
  cases Read.det hy hrw
  exact Value.LoanSpineCrossFact.of_hiddenFree hD hhw (hΘs _ _ _ hΘ) ha hap
    (hwf P₁ _ _ _ _ _ _ hr₁) (Value.LoanSpineAlong.read_suffix _ hP' hrw) (hok'.of_read hrw) hyr
    hfull hτp hnode


/-- **The ActNorm crossing** (R27.12 §2, R24.3; item 5): an `Env.ActNormStep` NORMs `M` along the
    loan spine `P` of an activated node's content `c` (header-less: every borrow crossed there
    has a stored form). Each such crossing is harmless, in every clause context below `Γ^Ω`, when
    `M`'s view `a` is hidden and unprotected (the targets of the live pass; a dead view is
    `Value.LoanSpineCrossTracked.of_deadView`), the spine's crossed promises and visible
    shared-loan regions name no hidden lifetime, and `M` has its full form. -/
theorem Env.ActNormStep.crossTracked {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {i : Nat}
    {Ω Ω' : Env} (h : Env.ActNormStep D Δ Γ i Ω Ω') :
    ∃ (x : String) (root out : Value) (Q : PathElems) (u c c' : Value) (τ_s : BC.Ty)
      (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value),
      Ω.bindings[i]? = some (.named x, root) ∧ Read root Q u ∧ u.childAt .loan = some c ∧
      Write root Q (u.actSet c') out ∧ u.actStored = some τ_s ∧
      c.LoanSpineAlong false P ∧ Read c P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      Write c P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) c' ∧ Ω' = Ω.update i out ∧
      ∀ (a : Lifetime), α = some a → D.WellFormed → Env.HiddenWf Γ Ω → a ∈ Ω.hidden →
        a ∉ Env.prot Γ Ω →
        c.NormSpineOK (fun τ' => ∀ x ∈ τ'.lifetimes, x ∉ Ω.hidden)
          (fun β => ∀ x, β = some x → x ∉ Ω.hidden) P →
        (∀ P₁ ℓ' α₀' α' τ0' τ' w', Read c P₁ (.mutBorrow ℓ' α₀' α' τ0' τ' w') →
          w'.toBC.WellFormed D Δ.toBC) →
        HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p → τ_p.WellFormed D Δ.toBC →
        ∀ (Sel : PathElems → Lifetime → Option Lifetime → Prop)
          (Θs : Lifetime → Option Lifetime → LftCtx → Prop),
          (∀ α₀' α' Θ, Θs α₀' α' Θ → BC.CtxBelow (Env.hctx Γ Ω) Θ) →
          c.LoanSpineCrossTracked D Δ Sel Θs P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
    hc, -, hP, hrc, hwP, -, -, -, -, hΩ⟩ := h
  refine ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, hrK, hc, hwK, hs, hP,
    hrc, hwP, hΩ, fun a ha hD hhw hah hap hok hwf hfull hτp Sel Θs hΘs => ?_⟩
  subst ha
  exact Value.LoanSpineCrossTracked.of_hiddenFree hD hhw hah hap hP hok hrc hwf hfull hτp hΘs

/-- **The location of a write in a folded value's field** (links a step's spine to `Ω`): the
    named binding `i` holds `root`, the folded value read at `Q` has `f` as its field `k`, and
    `Ω'` is `Ω` with the field replaced by `f'`. -/
def Env.FieldSpineAt (Ω Ω' : Env) (i : Nat) (f f' : Value) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (hdr : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length),
    Ω.bindings[i]? = some (.named x, root) ∧ Read root Q (.adt T n false hdr τs vs ηs ζ φ) ∧
    vs[k] = f ∧ Write root Q (.adt T n false hdr τs (vs.set k f') ηs ζ φ) out ∧
    Ω' = Ω.update i out

/-- **The location of a write in an activated content** (links an ActNorm's spine to `Ω`). -/
def Env.ActSpineAt (Ω Ω' : Env) (i : Nat) (c c' : Value) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (u : Value),
    Ω.bindings[i]? = some (.named x, root) ∧ Read root Q u ∧ u.childAt .loan = some c ∧
    Write root Q (u.actSet c') out ∧ Ω' = Ω.update i out

/-- **The NORM-at-depth crossing** (R27.12 §2, R18.2): an `Env.NormStepAtDepthF` NORMs `M`
    along the loan spine `P` of a folded value's field `vs[k]`; the crossed borrows below loan
    nodes are header-less. Same conditions as `Env.ActNormStep.crossTracked`. -/
theorem Env.NormStepAtDepthF.crossTracked {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.NormStepAtDepthF D Δ Γ i Ω Ω') :
    ∃ (f f' : Value) (P : PathElems) (act : Bool) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Env.FieldSpineAt Ω Ω' i f f' ∧
      f.LoanSpineAlong act P ∧ Read f P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      Write f P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f' ∧
      ∀ (a : Lifetime), α = some a → D.WellFormed → Env.HiddenWf Γ Ω → a ∈ Ω.hidden →
        a ∉ Env.prot Γ Ω →
        f.NormSpineOK (fun τ' => ∀ x ∈ τ'.lifetimes, x ∉ Ω.hidden)
          (fun β => ∀ x, β = some x → x ∉ Ω.hidden) P →
        (∀ P₁ ℓ' α₀' α' τ0' τ' w', Read f P₁ (.mutBorrow ℓ' α₀' α' τ0' τ' w') →
          w'.toBC.WellFormed D Δ.toBC) →
        HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p → τ_p.WellFormed D Δ.toBC →
        ∀ (Sel : PathElems → Lifetime → Option Lifetime → Prop)
          (Θs : Lifetime → Option Lifetime → LftCtx → Prop),
          (∀ α₀' α' Θ, Θs α₀' α' Θ → BC.CtxBelow (Env.hctx Γ Ω) Θ) →
          f.LoanSpineCrossTracked D Δ Sel Θs P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
    f', act, hget, -, hrK, hwK, -, hP, -, hrc, hwP, -, -, -, hΩ⟩ := h
  refine ⟨vs[k], f', P, act, ℓ, α₀, α, τ_p_0, τ_p, w,
    ⟨x, root, out, Q, T, n, _, τs, vs, ηs, ζ, φ, k, hk, hget, hrK, rfl, hwK, hΩ⟩, hP, hrc, hwP,
    fun a ha hD hhw hah hap hok hwf hfull hτp Sel Θs hΘs => ?_⟩
  subst ha
  exact Value.LoanSpineCrossTracked.of_hiddenFree hD hhw hah hap hP hok hrc hwf hfull hτp hΘs

/-- The clause contexts of the carry (`thaw(Γ)^Ω` and its kills) are below `Γ^Ω`. -/
theorem BC.CtxBelow.hctx_thaw_kill (Γ : LftCtx) (Ω : Env) (c : Option Lifetime) :
    BC.CtxBelow (Env.hctx Γ Ω) ((Env.hctx Γ.thaw Ω).killOpt c) :=
  (BC.CtxBelow.of_le (Env.hctx_le_thaw Γ Ω) (Env.hctx_thaw_le Γ Ω)
    (fun _ h => by simpa [Env.hctx, BC.LftCtx.thaw] using h)).kill c

end BorrowCheck.LLBCA

end
