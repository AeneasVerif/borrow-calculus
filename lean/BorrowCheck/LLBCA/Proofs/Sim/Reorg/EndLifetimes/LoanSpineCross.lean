module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndPins
public import BorrowCheck.LLBCA.Proofs.Typing.BotRegionPin
public import BorrowCheck.BC.Proofs.StructPathInv
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FoldedFieldsAtEmpty
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldContext

/-!
# Loan-spine crossings (`reports/bc3-hcs-design-v17.md` R27.12 §2, F2; R18.2, R24.3)

`Env.NormStepAtDepthF`, `Env.LowerStepAtDepthF` (`Value.LoanSpineAlong`) and `Env.ActNormStep`
(inside an activated content) rewrite a node `M` below mutable borrows `E₂` that may sit below
shared, fake or reserved(`true`) loans or inside activated contents. Such an `E₂` has no BC header
(`Env.BCHeaderAt`), so under DF⁺ its form stays **stored**, and the step must re-establish it:
`E₂.w ≤ τ_p(E₂)` before the step must give `E₂.w' ≤ τ_p(E₂)` after it, in the clause's context
`Θ` (the crossing fact, `Value.LoanSpineCrossFact`).

This file collects the crossing arguments as standalone lemmas over a crossed borrow's content
and promise, independent of the borrow's position (hence of its header):

* `Value.LoanSpineCrossFact.of_le`: the step's leaf is a subtype of the old node in `Θ` (at every
  index); the general congruence (`BC.SubtypeTF.replaceIn_le`), through any loan spine;
* `Value.LoanSpineCrossFact.of_deadView`: NORM of `M` whose view is dead in `Θ` (instance of
  `of_le`, R9.2 (ii) leaf);
* `Value.LoanSpineCrossFact.of_deadRegion`: NORM of `M` reached **structurally** from `E₂.w`
  where `τ_p(E₂)` has `&β mut` with `β` dead in `Θ` at `M`'s image (R18.2's "`x` dead or `∅`");
* `HasType.normCross_struct_cases`: R18.2's case split at a structural crossing, in any `Θ`;
* `HasType.normCross_struct_hidden`: the same in `Γ^Ω` for a hidden, unprotected view (the R18.2
  / R24.3 setup): harmless, or the region at `M`'s image is a hidden lifetime anchored to `M`'s
  view (R18.2's persistence / arrival residue), or `τ_p(E₂)` leaves the mutable-borrow shape
  there (`⊥` / reserved borrow / non-structural head above);
* `Value.LoanSpineCrossTracked`: the crossing fact for every crossed borrow selected by the
  caller, the form the KI plugs in where WRAP's `Value.WrapCrossTracked` used to be.

Proof-only. No rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only: **the crossing fact** of a crossed mutable borrow of content `w` and promise `τ`,
    in the clause context `Θ`, for a write of `new` at the path `S` of `w`: its form survives the
    write. -/
def Value.LoanSpineCrossFact (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : LftCtx) (w : Value)
    (S : PathElems) (new : Value) (τ : BC.Ty) : Prop :=
  ∀ w', Write w S new w' → HasType D Δ Θ ∅ w τ → HasType D Δ Θ ∅ w' τ

/-- **The general crossing**: if the written node is, at every index, a subtype of the old one
    in `Θ`, every crossed form survives, along any loan spine (`Write.toBC_replaceIn`,
    `BC.SubtypeTF.replaceIn_le`). -/
theorem Value.LoanSpineCrossFact.of_le {Θ : LftCtx} {w old new : Value} {S : PathElems}
    {τ : BC.Ty} {act : Bool} (hwfσ : w.toBC.WellFormed D Δ.toBC)
    (hS : w.LoanSpineAlong act S) (hr : Read w S old)
    (hleaf : ∀ Α, BC.SubtypeTF D Δ.toBC Θ Α new.toBC old.toBC) :
    Value.LoanSpineCrossFact D Δ Θ w S new τ := by
  intro w' hw h
  exact BC.Subtype.trans
    (BC.SubtypeTF.replaceIn_le (Write.toBC_replaceIn S hS hr hw) hwfσ hleaf).toSubtype h

/-- **NORM below a crossed borrow, at a view dead in the clause context** (R9.2 (ii) leaf):
    `&∅ mut ≤ &α mut` when `α` is dead in `Θ`. -/
theorem Value.LoanSpineCrossFact.of_deadView {Θ : LftCtx} {w : Value} {S : PathElems}
    {τ : BC.Ty} {act : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v : Value} (hwfσ : w.toBC.WellFormed D Δ.toBC)
    (hS : w.LoanSpineAlong act S) (hr : Read w S (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hτp : τ_p.WellFormed D Δ.toBC) (hd : BC.LftDead Θ α) :
    Value.LoanSpineCrossFact D Δ Θ w S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v) τ :=
  Value.LoanSpineCrossFact.of_le hwfσ hS hr fun _ => by
    rw [Value.toBC, Value.toBC]
    exact BC.SubtypeTF.mutBorrow_none_le_dead hd hτp

/-- **NORM below a crossed borrow, at a structural position where the crossed promise has a dead
    region** (R18.2, "`x` dead or `∅`"; `BC.SubtypeTF.replace_norm_deadRegion`): the promise
    `τ` reads `&β mut (P | C)` at the image of the structural path `S`, `β` dead in `Θ`. -/
theorem Value.LoanSpineCrossFact.of_deadRegion (hD : D.WellFormed) {Θ : LftCtx} {w : Value}
    {S : PathElems} {τ : BC.Ty} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v : Value} {β : Option Lifetime} {P C : BC.Ty}
    (hwfσ : w.toBC.WellFormed D Δ.toBC) (hS : w.StructAlong S)
    (hr : Read w S (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hτS : BC.Ty.StructAt τ (PathElems.toBCS S) (.mutBorrow β P C)) (hb : BC.LftDead Θ β)
    (hndr : ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC Θ ∅ w.toBC τ (PathElems.toBCS S))
    (hodr : BC.SubtypeTF.OnlyDeadRight D Δ.toBC Θ ∅ α β τ_p v.toBC P C →
      BC.Subtype D Δ.toBC Θ ∅ v.toBC τ_p) :
    Value.LoanSpineCrossFact D Δ Θ w S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v) τ := by
  intro w' hw h
  have hrep := Write.toBC_replaceAt_struct S hS hr hw
  have hσS := Read.structAt_toBC hr hS
  simp only [Value.toBC] at hrep hσS
  rcases BC.SubtypeTF.replace_norm_deadRegion hD hσS hwfσ (h.toTransFree hD hwfσ) hτS hb hrep
    with hle | hdra | ⟨hodr', hnpc⟩
  · exact hle.toSubtype
  · exact absurd hdra hndr
  · exact absurd (hodr hodr') hnpc

/-- **R18.2's case split at a structural crossing**, in any clause context `Θ`: the crossed
    promise `τ`, read along the structural path `S` of the crossed content `w` to `M = &α mut`,
    either
    * reads a mutable borrow `&β mut (P | C)` there with `β ≤ α` in `Θ`, and the crossing is
      harmless as soon as `β` is dead in `Θ`; or
    * reads there a node that is not a mutable borrow (`⊥`, a reserved borrow); or
    * leaves the structural heads strictly above (a `⊥`, a loan, an ADT header). -/
theorem HasType.normCross_struct_cases (hD : D.WellFormed) {Θ : LftCtx} {w : Value}
    {S : PathElems} {τ : BC.Ty} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v : Value}
    (h : HasType D Δ Θ ∅ w τ) (hwfσ : w.toBC.WellFormed D Δ.toBC) (hS : w.StructAlong S)
    (hr : Read w S (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)) :
    (∃ (β : Option Lifetime) (P C : BC.Ty),
        BC.Ty.StructAt τ (PathElems.toBCS S) (.mutBorrow β P C) ∧ BC.LftLe Θ β α ∧
        (BC.LftDead Θ β →
          (BC.SubtypeTF.OnlyDeadRight D Δ.toBC Θ ∅ α β τ_p v.toBC P C →
            BC.Subtype D Δ.toBC Θ ∅ v.toBC τ_p) →
          Value.LoanSpineCrossFact D Δ Θ w S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v) τ)) ∨
      (∃ τu, BC.Ty.StructAt τ (PathElems.toBCS S) τu ∧
        ∀ (β : Option Lifetime) (P C : BC.Ty), τu ≠ .mutBorrow β P C) ∨
      (∃ Q₁ e Q₂ τ₁, PathElems.toBCS S = Q₁ ++ e :: Q₂ ∧ BC.Ty.StructAt τ Q₁ τ₁ ∧
        ¬ τ₁.StructHead) ∨
      BC.SubtypeTF.DeadRightAlong D Δ.toBC Θ ∅ w.toBC τ (PathElems.toBCS S) := by
  by_cases hndr : BC.SubtypeTF.DeadRightAlong D Δ.toBC Θ ∅ w.toBC τ (PathElems.toBCS S)
  · exact .inr (.inr (.inr hndr))
  have hσS := Read.structAt_toBC hr hS
  simp only [Value.toBC] at hσS
  rcases BC.SubtypeTF.structPath_inv hσS hwfσ (h.toTransFree hD hwfσ) with
    ⟨τu, hst, hsub, -⟩ | hout
  · by_cases hmb : ∃ (β : Option Lifetime) (P C : BC.Ty), τu = .mutBorrow β P C
    · obtain ⟨β, P, C, rfl⟩ := hmb
      rw [BC.Ty.alphaS_empty] at hsub
      exact .inl ⟨β, P, C, hst, BC.SubtypeTF.mutBorrow_lftLe hsub,
        fun hb hodr => Value.LoanSpineCrossFact.of_deadRegion hD hwfσ hS hr hst hb hndr hodr⟩
    · exact .inr (.inl ⟨τu, hst, fun β P C he => hmb ⟨β, P, C, he⟩⟩)
  · exact .inr (.inr (by simpa only [or_assoc] using hout))

/-- **R18.2 / R24.3 at a structural crossing, in `Γ^Ω`, for a hidden unprotected view** (the
    NORM targets of the live pass): the crossing is harmless, unless the crossed promise's region
    at `M`'s image is a hidden lifetime anchored to `M`'s view (R18.2's residue, discharged there
    by persistence for pre-existing `M` and by `killStep_loan_snapshot_le` for arrivals), or the
    crossed promise is not a mutable borrow there (`⊥` / reserved borrow, or a non-structural
    head above: R18.1's "`⊥` above" row). A live visible region would protect the view
    (`Env.liveLe_hidden_cases`). -/
theorem HasType.normCross_struct_hidden (hD : D.WellFormed) {Γ : LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {w : Value} {S : PathElems} {τ : BC.Ty} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {v : Value}
    (h : HasType D Δ (Env.hctx Γ Ω) ∅ w τ) (hwfσ : w.toBC.WellFormed D Δ.toBC)
    (hS : w.StructAlong S) (hr : Read w S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p v))
    (ha : a ∈ Ω.hidden) (hap : a ∉ Env.prot Γ Ω) :
    (∃ (β : Option Lifetime) (P C : BC.Ty),
        BC.Ty.StructAt τ (PathElems.toBCS S) (.mutBorrow β P C) ∧
        ((BC.SubtypeTF.OnlyDeadRight D Δ.toBC (Env.hctx Γ Ω) ∅ (some a) β τ_p v.toBC P C →
            BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v.toBC τ_p) →
          Value.LoanSpineCrossFact D Δ (Env.hctx Γ Ω) w S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v) τ)) ∨
      (∃ (ζ : Lifetime) (P C : BC.Ty),
        BC.Ty.StructAt τ (PathElems.toBCS S) (.mutBorrow (some ζ) P C) ∧ ζ ∈ Ω.hidden ∧
        Relation.ReflTransGen (Env.AnchorStep Ω) ζ a) ∨
      (∃ τu, BC.Ty.StructAt τ (PathElems.toBCS S) τu ∧
        ∀ (β : Option Lifetime) (P C : BC.Ty), τu ≠ .mutBorrow β P C) ∨
      (∃ Q₁ e Q₂ τ₁, PathElems.toBCS S = Q₁ ++ e :: Q₂ ∧ BC.Ty.StructAt τ Q₁ τ₁ ∧
        ¬ τ₁.StructHead) ∨
      BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ (PathElems.toBCS S) := by
  rcases HasType.normCross_struct_cases hD h hwfσ hS hr with
    ⟨β, P, C, hst, hle, hx⟩ | hno | hout
  · rcases Env.liveLe_hidden_cases hhw ha hle with hd | hp | ⟨ζ, rfl, hζ, hch⟩
    · exact .inl ⟨β, P, C, hst, hx hd⟩
    · exact absurd hp hap
    · exact .inr (.inl ⟨ζ, P, C, hst, hζ, hch⟩)
  · exact .inr (.inr (.inl hno))
  · exact .inr (.inr (.inr hout))

/-- A loan spine continues below any of its nodes. -/
theorem Value.LoanSpineAlong.read_suffix {act : Bool} :
    ∀ (P₁ : PathElems) {P₂ : PathElems} {v x : Value}, v.LoanSpineAlong act (P₁ ++ P₂) →
      Read v P₁ x → x.LoanSpineAlong act P₂
  | [], _, v, x, h, hr => by
      cases Read.det hr (.base rfl rfl)
      exact h
  | e :: P₁, P₂, v, x, h, hr => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact Value.LoanSpineAlong.read_suffix P₁ (Value.LoanSpineAlong.child h hc).1 hrc

/-- A write through a crossed mutable borrow keeps the borrow and writes its content. -/
theorem Write.crossed_mutBorrow {f f' new : Value} {P₁ P₂ : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : Write f (P₁ ++ .deref :: P₂) new f') :
    ∃ w', Write w P₂ new w' ∧ Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
  obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := Write.split hw
  cases Read.det hr₁ hr
  cases hw₁ with
  | derefMutBorrow hv hP hout hinner =>
      injection hv with h1 h2 h3 h4 h5 h6
      subst h1 h2 h3 h4 h5 h6
      injection hP with _ hS
      subst hS hout
      exact ⟨_, hinner, hw₀.readback⟩
  | _ => simp_all

/-- Proof-only: **the crossing fact for every crossed borrow selected by `Sel`** (its prefix path
    and lifetimes), in each of its clause contexts `Θs`: the loan-spine analogue of
    `Value.WrapCrossTracked`. The KI chooses `Sel` = the header-less tracked subjects. -/
def Value.LoanSpineCrossTracked (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Sel : PathElems → Lifetime → Option Lifetime → Prop)
    (Θs : Lifetime → Option Lifetime → LftCtx → Prop) (f : Value) (P : PathElems)
    (new : Value) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
    Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Sel P₁ α₀ α →
    ∀ Θ, Θs α₀ α Θ → Value.LoanSpineCrossFact D Δ Θ w P₂ new τ_p

/-- **The crossed forms after the write**: every selected crossed borrow is still there after the
    write, with a content whose form holds in each clause context in which the old one held. -/
theorem Value.LoanSpineCrossTracked.forms {Sel : PathElems → Lifetime → Option Lifetime → Prop}
    {Θs : Lifetime → Option Lifetime → LftCtx → Prop} {f f' new : Value} {P : PathElems}
    (hc : Value.LoanSpineCrossTracked D Δ Sel Θs f P new) (hw : Write f P new f')
    {P₁ P₂ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hP : P = P₁ ++ .deref :: P₂)
    (hr : Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hsel : Sel P₁ α₀ α) :
    ∃ w', Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
      ∀ Θ, Θs α₀ α Θ → HasType D Δ Θ ∅ w τ_p → HasType D Δ Θ ∅ w' τ_p := by
  subst hP
  obtain ⟨w', hw', hr'⟩ := Write.crossed_mutBorrow hr hw
  exact ⟨w', hr', fun Θ hΘ => hc P₁ P₂ ℓ α₀ α τ_p_0 τ_p w rfl hr hsel Θ hΘ w' hw'⟩

/-- **Every crossing is harmless at a view dead in every clause context** (NORM at a dead view:
    the fold pass's `Value.normReadyAlong_of_dead`, and the End exit's NORMs of already dead
    views), through any loan spine, activated contents included. -/
theorem Value.LoanSpineCrossTracked.of_deadView
    {Sel : PathElems → Lifetime → Option Lifetime → Prop}
    {Θs : Lifetime → Option Lifetime → LftCtx → Prop} {f : Value} {P : PathElems} {act : Bool}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v : Value}
    (hP : f.LoanSpineAlong act P) (hr : Read f P (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hτp : τ_p.WellFormed D Δ.toBC)
    (hwf : ∀ P₁ ℓ' α₀' α' τ_p_0' τ_p' w, Read f P₁ (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w) →
      w.toBC.WellFormed D Δ.toBC)
    (hd : ∀ α₀' α' Θ, Θs α₀' α' Θ → BC.LftDead Θ α) :
    Value.LoanSpineCrossTracked D Δ Sel Θs f P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v) := by
  intro P₁ P₂ ℓ' α₀' α' τ_p_0' τ_p' w hPe hr₁ _ Θ hΘ
  subst hPe
  obtain ⟨x, hx, hrx⟩ := Read.split hr
  cases Read.det hx hr₁
  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hrx
  simp only [Value.childAt, Option.some.injEq] at hc
  subst hc
  have hS : w.LoanSpineAlong act P₂ := by
    have hP' : f.LoanSpineAlong act ((P₁ ++ [.deref]) ++ P₂) := by simpa using hP
    exact Value.LoanSpineAlong.read_suffix (P₁ ++ [.deref]) hP'
      (hr₁.append (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩))
  exact Value.LoanSpineCrossFact.of_deadView (hwf P₁ _ _ _ _ _ _ hr₁) hS hrc hτp
    (hd α₀' α' Θ hΘ)


/-- **The pass's own NORM / LOWER target is never a tracked subject of the pass's carry**
    (F7, `Env.FoldPassCarry` tracks lifetimes frozen in the pass's context `hideBase Γ γs`): its
    initial lifetime is one the pass visits (`A`: in `γs`, not frozen by `HideCtx`, or hidden,
    hence outside the context's lifetimes by `hidden_wf`). So in an outer frame only the
    **crossed** borrows of such a step can carry a clause (`Value.LoanSpineCrossTracked`). -/
theorem HideCtx.passTarget_not_frozen {Γ : LftCtx} {γs : List Lifetime} (hh : HideCtx Γ γs)
    {Ω : Env} (hhw : Env.HiddenWf (hideBase Γ γs) Ω) {A : Lifetime → Prop}
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden) {α₀ : Lifetime} (hA : A α₀) :
    α₀ ∉ (hideBase Γ γs).frozen := by
  intro hfr
  rcases hAh α₀ hA with hγ | hhid
  · have hm : α₀ ∈ γs.toFinset ∩ Γ.frozen :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hh.base_frozen ▸ hfr⟩
    rw [hh.notFrozen] at hm
    exact Finset.notMem_empty _ hm
  · have hm : α₀ ∈ Ω.hidden.toFinset ∩ (hideBase Γ γs).lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hhid,
        Finset.mem_union_right _ hfr⟩
    rw [hhw.2.1] at hm
    exact Finset.notMem_empty _ hm


/-- A view dead in the step's context `Γ^Ω` is dead in every clause context above it, full form
    and kill-steps alike (the `hd` of `Value.LoanSpineCrossTracked.of_deadView`; the carry's
    clause contexts are `hctx(Ξ.thaw, Ω')` and its kills, `Env.hctx_le_thaw`). -/
theorem BC.LftDead.clauseCtx {K Θ : LftCtx} {α : Option Lifetime} (hd : BC.LftDead K α)
    (hle : BC.Ctx.Le K Θ) : BC.LftDead Θ α ∧ ∀ x, BC.LftDead (Θ.killOpt x) α :=
  ⟨hle.lftDead hd, fun x => (BC.Ctx.Le.kill_self Θ x).lftDead (hle.lftDead hd)⟩

end BorrowCheck.LLBCA

end
