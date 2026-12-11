module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OrcLoanForgettable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldBlockerForms
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RevealCover
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicAnchors

/-!
# E1: the coverage of a non-frozen outer loan, and K4 through blockers (rounds 51–52)

E1 (`reports/bc3-w3-r50.md` §2, restated after `reports/bc3-inv-blocker.md`): a non-visible outer
mutable loan on a forget-free path, whose initial lifetime is not frozen, lies below a visible
content container `y` and is read from `y`'s child along a forget-free, `var`-free path
(`Env.outerNonFrozenLoan_underCover`, with its value-level form `Value.loanCover_read`). The read
leaves the visible region at a content container (`Value.isContentContainer_of_invisible`); the
`var` payloads are frozen and the forgettability sources are excluded. No cycle, hidden-set or
`ReorgInvariant` premise is used.

The read from `y`'s child may cross *BC blockers* (`Value.BcBlocks`: a nested content container, a
reserved loan `RL(true)`, an `ifThenElse` node; crate NHL2 reaches the nested fold), so it is not a
`Value.BcSeeAt` read in general. K4 survives them: forgettability descends through every node that
is neither a forgettability source nor a `var` payload (`Value.forgettable_childStep`, the seven
one-node steps of `reports/bc3-inv-blocker.md` §3 for the blockers, `BC.Forgettable.descend` for
the transparent ones), given the node's well-formedness and dead fold anchors
(`hidden_wf_end`'s `AnchorsDead`). Hence `Env.OuterRevealedCovered.loanForgettable_read`, the K4
leaf `Env.giveBack_landedKillForm_read` and its E1 form `Env.k4_landedKillForm_read`, the
`Read`-based replacements of `loanForgettable_bc`, `giveBack_landedKillForm` and
`k4_landedKillForm`. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only: the nodes that stop a `Value.BcSeeAt` read without being a forgettability source or
    a `var` payload: the content containers, the reserved loans `RL(true)`, `ifThenElse` and the
    sets of variants. -/
def Value.BcBlocks : Value → Prop
  | .pinnedMutBorrow .. | .cyclicMutBorrow .. | .activatedResLoan .. | .activatedResBorrow .. =>
      True
  | .adt _ _ false _ _ _ _ _ _ => True
  | .resLoan true .. => True
  | .ifThenElse .. => True
  | .variants .. => True
  | _ => False

/-- A step from a node that is neither a forgettability source nor a `var` payload is a
    `Value.BcSeeAt` step or starts at a blocker. -/
theorem Value.bcStep_or_blocks {c c' : Value} {e : PathElem} (hc : c.childAt e = some c')
    (hf : c.forgetSourceAt e = none) (hnv : ∀ name w, c ≠ .var name w) :
    (∀ P x, Value.BcSeeAt c' P x → Value.BcSeeAt c (e :: P) x) ∨ c.BcBlocks := by
  cases c with
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | some w =>
          cases e with
          | bot => simp [Value.forgetSourceAt] at hf
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | var name w => exact absurd rfl (hnv name w)
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          exact .inl fun _ _ h => .tuple hc h
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | box w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl fun _ _ h => .box h
      | var | field | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | mutBorrow =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl fun _ _ h => .mutBorrow h
      | var | field | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | fakeMutLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl fun _ _ h => .fakeMutLoan h
      | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | shrLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl fun _ _ h => .shrLoan h
      | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | adt T n b =>
      cases b with
      | true =>
          cases e with
          | field i =>
              simp only [Value.childAt] at hc
              exact .inl fun _ _ h => .cons hc h
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
      | false => exact .inr trivial
  | resLoan res =>
      cases res with
      | true => exact .inr trivial
      | false =>
          cases e with
          | loan => simp [Value.forgetSourceAt] at hf
          | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | bot o =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | some =>
          cases e with
          | bot => simp [Value.forgetSourceAt] at hf
          | var | field | deref | cycle | loan | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan =>
      cases e with
      | loan => simp [Value.forgetSourceAt] at hf
      | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | cyclicResLoan =>
      cases e with
      | loan => simp [Value.forgetSourceAt] at hf
      | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow | ifThenElse
  | variants => exact .inr trivial

/-- A content container is a BC blocker. -/
theorem Value.IsContentContainer.bcBlocks {y : Value} (h : y.IsContentContainer) : y.BcBlocks := by
  cases y with
  | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow => trivial
  | adt T n b =>
      cases b with
      | false => trivial
      | true => exact absurd h id
  | lit | var | tuple | mutLoan | cyclicMutLoan | mutBorrow | deadMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resLoan | resBorrow | cyclicResLoan
  | cyclicResBorrow | box | bot | fnPtr | ifThenElse | variants => exact absurd h id

/-- The first invisible step of a read, from a node that is neither a forgettability source nor a
    `var` payload, nor a set of variants without an entry for its actual constructor, is a step
    into a content container. -/
theorem Value.isContentContainer_of_invisible {x c : Value} {e : PathElem}
    (hc : x.childAt e = some c) (hv : x.visibleChildAt e = none) (hf : x.forgetSourceAt e = none)
    (hnv : ∀ name w, x ≠ .var name w)
    (hvg : ∀ T n τs vs V, x = .variants T n τs vs V → n < V.length) : x.IsContentContainer := by
  cases x with
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | some w =>
          cases e with
          | bot => simp [Value.forgetSourceAt] at hf
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | var name w => exact absurd rfl (hnv name w)
  | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow => trivial
  | tuple =>
      cases e with
      | field => simp [Value.childAt, Value.visibleChildAt] at hc hv; simp [hv] at hc
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | adt T n b =>
      cases b with
      | false => trivial
      | true =>
          cases e with
          | field => simp [Value.childAt, Value.visibleChildAt] at hc hv; simp [hv] at hc
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | variants T n τs vs V =>
      cases e with
      | field =>
          have hn := hvg T n τs vs V rfl
          simp [Value.childAt, Value.visibleChildAt, hn] at hc hv
          simp [hv] at hc
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | box | mutBorrow =>
      cases e with
      | deref => simp [Value.visibleChildAt] at hv
      | var | field | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | fakeMutLoan | shrLoan =>
      cases e with
      | loan => simp [Value.visibleChildAt] at hv
      | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | ifThenElse =>
      cases e with
      | ifThenElse => simp [Value.visibleChildAt] at hv
      | var | field | deref | cycle | bot | loan => simp [Value.childAt] at hc
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan => simp [Value.visibleChildAt] at hv
          | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hc
      | false =>
          cases e with
          | loan => simp [Value.forgetSourceAt] at hf
          | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | bot o =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | some =>
          cases e with
          | bot => simp [Value.forgetSourceAt] at hf
          | var | field | deref | cycle | loan | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan | cyclicResLoan =>
      cases e with
      | loan => simp [Value.forgetSourceAt] at hf
      | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hc


/-- A fold anchor of a node read on a forget-free path below a node whose anchors are dead is
    dead: `anchors_dead` descends to every child that is not a forgettability source. -/
theorem Value.AnchorsDead.child_forgetFree {Γ : BC.LftCtx} {x c : Value} {e : PathElem}
    (h : x.AnchorsDead Γ) (hc : x.childAt e = some c) (hfs : x.forgetSourceAt e = none) :
    c.AnchorsDead Γ := by
  cases x with
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | some w =>
          cases e with
          | bot => simp [Value.forgetSourceAt] at hfs
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact Values.AnchorsDead.get h i hi
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | adt =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact Values.AnchorsDead.get h.2 i hi
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | variants =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact Values.AnchorsDead.get h i hi
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | bot o =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | some =>
          cases e with
          | bot => simp [Value.forgetSourceAt] at hfs
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | var | box | mutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan
  | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan | cyclicMutBorrow
  | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp_all [Value.childAt, Value.AnchorsDead]

/-- The anchors read on a forget-free path below a node whose anchors are dead are dead. -/
theorem Value.AnchorsDead.read_forgetFree {Γ : BC.LftCtx} {y : Value} :
    ∀ {x : Value} {P : PathElems}, x.AnchorsDead Γ → Read x P y → x.ForgetFreeAlong P →
      y.AnchorsDead Γ
  | x, [], h, hr, _ => by
      cases Read.det hr (.base rfl rfl)
      exact h
  | x, e :: P, h, hr, hff => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact Value.AnchorsDead.read_forgetFree (h.child_forgetFree hc hff.1) hrc (hff.2 c hc)

section ForgetSteps

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ : BC.LftCtx} {Αx : BC.LftSet} {ad : Bool}
  {A : BC.LftSet} {i : Bool}

/-- Through a pinned mutable borrow: its content is typed at the stored current view, which
    Forgettable-MutableBorrow forgets (`reports/bc3-inv-blocker.md` §3, `InvBF.pmb`). -/
theorem Value.forgetStep_pmb (hD : D.WellFormed) {ℓ : LoanId} {α₀ : Lifetime}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v : Value}
    (hw : (Value.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v).WellFormed D Δ Θ Αx ad)
    (hf : BC.Forgettable D Δ.toBC Θ A i (Value.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v).toBC) :
    ∃ A' i', BC.Forgettable D Δ.toBC Θ A' i' v.toBC := by
  have hbw := (hw.weak hD).toBCWF
  have hh := hf.forgetHead hD hbw
  simp only [Value.toBC, BC.ForgetHead] at hh
  simp only [Value.WellFormed] at hw
  obtain ⟨_, _, hty, _⟩ := hw
  exact ⟨∅, true, .subtype hty hh.right.change_alpha_inside⟩

/-- Through a cyclic mutable borrow (`InvBF.cmb`). -/
theorem Value.forgetStep_cmb (hD : D.WellFormed) {ℓ : LoanId} {Α_c : Finset (Option Lifetime)}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v : Value}
    (hw : (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v).WellFormed D Δ Θ Αx ad)
    (hf : BC.Forgettable D Δ.toBC Θ A i
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v).toBC) :
    ∃ A' i', BC.Forgettable D Δ.toBC Θ A' i' v.toBC := by
  have hbw := (hw.weak hD).toBCWF
  have hh := hf.forgetHead hD hbw
  simp only [Value.toBC, BC.ForgetHead] at hh
  simp only [Value.WellFormed] at hw
  obtain ⟨_, _, hty, _⟩ := hw
  exact ⟨∅, true, .subtype hty hh.right.change_alpha_inside⟩

/-- Through an activated reserved borrow: Forgettable-ReservedBorrow's head is
    Forgettable-MutableBorrow of the content's type (`InvBF.arb`). -/
theorem Value.forgetStep_arb (hD : D.WellFormed) {α : Option Lifetime} {τ_p : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {v : Value}
    (hw : (Value.activatedResBorrow α τ_p β τ_f v).WellFormed D Δ Θ Αx ad)
    (hf : BC.Forgettable D Δ.toBC Θ A i (Value.activatedResBorrow α τ_p β τ_f v).toBC) :
    ∃ A' i', BC.Forgettable D Δ.toBC Θ A' i' v.toBC := by
  have hbw := (hw.weak hD).toBCWF
  have hh := hf.forgetHead hD hbw
  simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
  simp only [Value.WellFormed] at hw
  obtain ⟨_, _, hty⟩ := hw
  obtain ⟨hsub, hfp⟩ := hh
  simp only [BC.LftVar.monadLift_eq_ofOpt] at hty
  exact ⟨Αx, i, .subtype hty (.mutBorrow (β := β) (by simp) hsub hfp.change_alpha_inside)⟩

/-- Through a live reservation: Forgettable-ReservedLoan's head forgets the retained content's
    view (`InvBF.rlTrue`). -/
theorem Value.forgetStep_rlTrue (hD : D.WellFormed) {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Ty} {v : Value} {vis : Bool} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hw : (Value.resLoan true ℓ α₀ α τ_p v vis β₀ β τ_f τs).WellFormed D Δ Θ Αx ad)
    (hf : BC.Forgettable D Δ.toBC Θ A i
      (Value.resLoan true ℓ α₀ α τ_p v vis β₀ β τ_f τs).toBC) :
    ∃ A' i', BC.Forgettable D Δ.toBC Θ A' i' v.toBC := by
  have hbw := (hw.weak hD).toBCWF
  have hh := hf.forgetHead hD hbw
  simp only [Value.toBC, BC.ForgetHead] at hh
  obtain ⟨⟨_, hc⟩, _⟩ := hh
  exact ⟨_, _, hc⟩

/-- Through a conditional value: both branches of a forgettable conditional type are forgettable
    (`InvBF.ite`). -/
theorem Value.forgetStep_ite (hD : D.WellFormed) {s : SymbolicId} {b : Bool} {v : Value}
    {τ₀ τ : BC.Ty} (hw : (Value.ifThenElse s b v τ₀ τ).WellFormed D Δ Θ Αx ad)
    (hf : BC.Forgettable D Δ.toBC Θ A i (Value.ifThenElse s b v τ₀ τ).toBC) :
    ∃ A' i', BC.Forgettable D Δ.toBC Θ A' i' v.toBC := by
  have hbw := (hw.weak hD).toBCWF
  have hh := hf.forgetHead hD hbw
  cases b with
  | true =>
      simp only [Value.toBC] at hh
      exact ⟨_, _, hh.left⟩
  | false =>
      simp only [Value.toBC] at hh
      exact ⟨_, _, hh.right⟩

/-- Through an activated reserved loan: Forgettable-ReservedLoan's head gives
    Forgettable-MutableLoan of the content's type, at the content's index (`InvBF.arl`). -/
theorem Value.forgetStep_arl (hD : D.WellFormed) {α : Option Lifetime} {τ_p τ_c : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {v : Value}
    (hw : (Value.activatedResLoan α τ_p τ_c β τ_f v).WellFormed D Δ Θ Αx ad)
    (hf : BC.Forgettable D Δ.toBC Θ A i (Value.activatedResLoan α τ_p τ_c β τ_f v).toBC) :
    ∃ A' i', BC.Forgettable D Δ.toBC Θ A' i' v.toBC := by
  have hbw := (hw.weak hD).toBCWF
  have hh := hf.forgetHead hD hbw
  simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
  obtain ⟨_, hside, hτ, _⟩ := hh
  have hml : BC.Forgettable D Δ.toBC Θ A i (.mutLoan (BC.LftVar.ofOpt β) τ_f) :=
    .mutLoan (β := β) (by simp) hτ (by simpa using hside)
  simp only [Value.WellFormed] at hw
  obtain ⟨_, _, _, hty⟩ := hw
  have hty' : HasType D Δ Θ (A ∪ Αx) v _ := hty.mono_alpha Finset.subset_union_right
  exact ⟨A ∪ Αx, i, .subtype (by simpa [HasType] using hty')
    (hml.mono_alpha Finset.subset_union_left)⟩

/-- Through a folded ADT value with a dead anchor: Forgettable-Adt's head forgets the field type
    instantiated with the hidden lifetimes, at which the field is typed in `kill(Θ, ζ) = Θ`
    (`InvBF.fold`). -/
theorem Value.forgetStep_fold (hD : D.WellFormed) {T : String} {n : Nat}
    {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} {c : Value}
    (hw : (Value.adt T n false hdr τs vs ηs ζ φ).WellFormed D Δ Θ Αx ad)
    (hζ : BC.LftDead Θ ζ) (hk : vs[k]? = some c)
    (hf : BC.Forgettable D Δ.toBC Θ A i (Value.adt T n false hdr τs vs ηs ζ φ).toBC) :
    ∃ A' i', BC.Forgettable D Δ.toBC Θ A' i' c.toBC := by
  have hbw := (hw.weak hD).toBCWF
  have hh := hf.forgetHead hD hbw
  simp only [Value.WellFormed] at hw
  obtain ⟨T_d, hT, _, _, _, _, _, _, hlen, _, htyp, _⟩ := hw
  simp only [Bool.false_eq_true, ↓reduceIte] at hlen htyp
  obtain ⟨hkl, hck⟩ := List.getElem?_eq_some_iff.mp hk
  have hkl' : k < (T_d.fieldTypesExists n ((Option.map Prod.fst hdr).getD []) τs
      (List.map some ηs)).length := hlen ▸ hkl
  have hty := htyp trivial k hkl hkl'
  rw [BC.LftCtx.kill_eq_of_dead hζ, hck] at hty
  have hfτ : BC.Forgettable D Δ.toBC Θ A i
      (T_d.fieldTypesExists n ((Option.map Prod.fst hdr).getD []) τs (List.map some ηs))[k] := by
    cases hdr with
    | none =>
        simp only [Value.toBC, BC.ForgetHead] at hh
        exact hh T_d hT n _ _ (List.getElem_mem hkl')
    | some h =>
        obtain ⟨αs, θ⟩ := h
        simp only [Value.toBC, BC.ForgetHead] at hh
        have := hh T_d hT n (List.map some ηs)
        simp only [Option.map_some, Option.getD_some] at hkl' ⊢
        refine this _ ?_
        convert List.getElem_mem hkl' using 2
        clear * -
        induction αs with
        | nil => rfl
        | cons a αs ih =>
            show List.map BC.LftVar.toFree? (_ :: _) = _
            rw [List.map_cons]
            congr 1
            cases a with
            | none => rfl
            | some => rfl
  exact ⟨A ∪ Αx, i, .subtype (BC.Subtype.mono_alpha hty Finset.subset_union_right)
    (hfτ.mono_alpha Finset.subset_union_left)⟩

/-- Through a set of variants: Forgettable-Variants' head forgets every field type of every
    variant, among which the fields of the actual constructor (an entry of the list of variants by
    well-formedness). -/
theorem Value.forgetStep_variants (hD : D.WellFormed) {T : String} {n : Nat} {τs : List BC.Ty}
    {vs : List Value} {V : List (Option (List BC.Ty))} {k : Nat} {c : Value}
    (hw : (Value.variants T n τs vs V).WellFormed D Δ Θ Αx ad) (hk : vs[k]? = some c)
    (hf : BC.Forgettable D Δ.toBC Θ A i (Value.variants T n τs vs V).toBC) :
    ∃ A' i', BC.Forgettable D Δ.toBC Θ A' i' c.toBC := by
  have hbw := (hw.weak hD).toBCWF
  have hh := hf.forgetHead hD hbw
  have hlk : BC.Variants.lookup (V.set n (some (vs.map Value.toBC))) n =
      some (vs.map Value.toBC) := BC.Variants.lookup_set_self hw.variants_lt_length_ksb
  simp only [Value.toBC, BC.ForgetHead] at hh
  exact ⟨A, i, hh _ (BC.Variants.lookup_mem hlk) _
    (List.mem_map_of_mem (List.mem_of_getElem? hk))⟩

/-- **One forgettability step through any node that is neither a forgettability source nor a
    `var` payload** (`reports/bc3-inv-blocker.md` §5): the transparent nodes by
    `BC.Forgettable.descend`, the blockers by the seven one-node steps; a fold needs its dead
    anchor. -/
theorem Value.forgettable_childStep (hD : D.WellFormed) {x c : Value} {e : PathElem}
    (hw : x.WellFormed D Δ Θ Αx ad) (had : x.AnchorsDead Θ) (hc : x.childAt e = some c)
    (hfs : x.forgetSourceAt e = none) (hnv : ∀ n w, x ≠ .var n w)
    (hf : BC.Forgettable D Δ.toBC Θ A i x.toBC) :
    ∃ A' i', BC.Forgettable D Δ.toBC Θ A' i' c.toBC := by
  rcases Value.bcStep_or_blocks hc hfs hnv with hstep | hb
  · exact BC.Forgettable.descend hD (hstep [] c .nil).forgetAt (hw.weak hD).toBCWF hf
  cases x with
  | pinnedMutBorrow =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact Value.forgetStep_pmb hD hw hf
      | var | field | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact Value.forgetStep_cmb hD hw hf
      | var | field | loan | deref | bot | ifThenElse => simp [Value.childAt] at hc
  | activatedResBorrow =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact Value.forgetStep_arb hD hw hf
      | var | field | cycle | deref | bot | ifThenElse => simp [Value.childAt] at hc
  | activatedResLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact Value.forgetStep_arl hD hw hf
      | var | field | cycle | deref | bot | ifThenElse => simp [Value.childAt] at hc
  | ifThenElse =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact Value.forgetStep_ite hD hw hf
      | var | field | cycle | deref | bot | loan => simp [Value.childAt] at hc
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact Value.forgetStep_rlTrue hD hw hf
          | var | field | cycle | deref | bot | ifThenElse => simp [Value.childAt] at hc
      | false => exact absurd hb id
  | adt T n b =>
      cases b with
      | false =>
          cases e with
          | field k => exact Value.forgetStep_fold hD hw had.1 hc hf
          | var | loan | cycle | deref | bot | ifThenElse => simp [Value.childAt] at hc
      | true => exact absurd hb id
  | variants =>
      cases e with
      | field k => exact Value.forgetStep_variants hD hw hc hf
      | var | loan | cycle | deref | bot | ifThenElse => simp [Value.childAt] at hc
  | lit | var | tuple | mutLoan | cyclicMutLoan | mutBorrow | deadMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResLoan
  | cyclicResBorrow | box | bot | fnPtr => exact absurd hb id

/-- **Forgettability descends along a forget-free, `var`-free read** below a well-formed node
    with dead fold anchors. -/
theorem Value.forgettable_descendRead (hD : D.WellFormed) {m : Value} :
    ∀ {x : Value} {R : PathElems} {Αx : BC.LftSet} {ad : Bool}, Read x R m →
      x.ForgetFreeAlong R → (∀ P e R' n w, R = P ++ e :: R' → ¬ Read x P (.var n w)) →
      x.WellFormed D Δ Θ Αx ad → x.AnchorsDead Θ → ∀ {A : BC.LftSet} {i : Bool},
      BC.Forgettable D Δ.toBC Θ A i x.toBC → ∃ A' i', BC.Forgettable D Δ.toBC Θ A' i' m.toBC
  | x, [], _, _, hr, _, _, _, _, _, _, hf => by
      cases Read.det hr (.base rfl rfl)
      exact ⟨_, _, hf⟩
  | x, e :: R, _, _, hr, hff, hnovar, hw, had, _, _, hf => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hnv : ∀ n w, x ≠ .var n w := fun n w h =>
        hnovar [] e R n w rfl (h ▸ .base rfl rfl)
      obtain ⟨A', i', hfc⟩ := Value.forgettable_childStep hD hw had hc hff.1 hnv hf
      exact Value.forgettable_descendRead hD hrc (hff.2 c hc)
        (fun P e' R' n w hR hrv => hnovar (e :: P) e' R' n w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨c, hc, hrv⟩))
        (hw.read_at (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩) hD) (had.child_forgetFree hc hff.1) hfc

end ForgetSteps

/-- **E1, value level**: a forget-free, non-visible read crossing no `var` payload, below a root
    whose sets of variants have an entry for their actual constructor (as well-formedness gives,
    `Value.WellFormed.variants_lt_length_ksb`), leaves the visible region at a content container
    `y`, from whose child it is a forget-free, `var`-free read. -/
theorem Value.loanCover_read {root m : Value} {Q : PathElems} (hr : Read root Q m)
    (hff : root.ForgetFreeAlong Q) (hnv : ¬ root.VisibleAlong Q)
    (hnovar : ∀ P e R name w, Q = P ++ e :: R → ¬ Read root P (.var name w))
    (hvg : ∀ P T n τs vs V, Read root P (.variants T n τs vs V) → n < V.length) :
    ∃ (Q₀ : PathElems) (e : PathElem) (R : PathElems) (y c : Value), Q = Q₀ ++ e :: R ∧
      root.VisibleAlong Q₀ ∧ Read root Q₀ y ∧ y.IsContentContainer ∧ y.childAt e = some c ∧
      Read c R m ∧ (∀ P e' R' name w, R = P ++ e' :: R' → ¬ Read c P (.var name w)) := by
  rcases DeadFormsImage.Read.split_firstInvisible_fbf hr with
      h | ⟨Q₀, e, R, y, c, rfl, hQ, hy, hc, hcv, hrc⟩
  · exact absurd h hnv
  have hffy : y.ForgetFreeAlong (e :: R) := Value.ForgetFreeAlong.right_of_read hff hy
  have hyv : ∀ name w, y ≠ .var name w := fun name w h =>
    hnovar Q₀ e R name w rfl (h ▸ hy)
  refine ⟨Q₀, e, R, y, c, rfl, hQ, hy,
    Value.isContentContainer_of_invisible hc hcv hffy.1 hyv
      (fun T n τs vs V h => hvg Q₀ T n τs vs V (h ▸ hy)), hc, hrc,
    fun P e' R' name w hR hrv => ?_⟩
  exact hnovar (Q₀ ++ e :: P) e' R' name w (by rw [hR]; simp)
    (Read.append hy (Read.cons_iff.mpr ⟨c, hc, hrv⟩))

/-- Proof-only (round 52): **E1, restated** (`reports/bc3-inv-blocker.md` §5): a non-visible outer
    mutable loan on a forget-free path, whose initial lifetime is not frozen, lies below a visible
    content container `y`, read from `y`'s child along a `var`-free path, provided the sets of
    variants below the root have an entry for their actual constructor. The `Read`-based
    replacement of `Env.OuterNonFrozenLoanUnderCover` (whose `Value.BcSeeAt` conclusion is FALSE at
    crate NHL2), proved by `Env.outerNonFrozenLoan_underCover`. -/
def Env.OuterNonFrozenLoanUnderCoverR : Prop :=
  ∀ {Γ : BC.LftCtx} {s : Env}, Env.VarPayloadsFrozen Γ s →
    ∀ {x : String} {root : Value} {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
    (BC.Binder.named x, root) ∈ s.outFrames.bindings →
    (∀ P T n σs vs V, Read root P (.variants T n σs vs V) → n < V.length) →
    Read root Q (.mutLoan vis ℓ α₀ α τ_f τs) → root.ForgetFreeAlong Q →
    α₀ ∉ Γ.frozen → ¬ root.VisibleAlong Q →
    ∃ (Q₀ : PathElems) (e : PathElem) (R : PathElems) (y c : Value), Q = Q₀ ++ e :: R ∧
      root.VisibleAlong Q₀ ∧ Read root Q₀ y ∧ y.IsContentContainer ∧ y.childAt e = some c ∧
      Read c R (.mutLoan vis ℓ α₀ α τ_f τs) ∧
      (∀ P e' R' name w, R = P ++ e' :: R' → ¬ Read c P (.var name w))

/-- **E1 (round 52)**: `Env.OuterNonFrozenLoanUnderCoverR` holds; a `var` payload on the path
    would freeze the loan's initial lifetime. -/
theorem Env.outerNonFrozenLoan_underCover : Env.OuterNonFrozenLoanUnderCoverR := by
  intro Γ s hvf x root Q vis ℓ α₀ α τ_f τs hmem hvg hr hff hα₀ hnv
  refine Value.loanCover_read hr hff hnv (fun P e R name w hQ hrv => ?_) hvg
  subst hQ
  obtain ⟨u, hu, hur⟩ := Read.split hr
  obtain rfl := Read.det hrv hu
  have hw : w.Frozen Γ := hvf _ (Env.mem_bindings_of_mem_outFrames hmem) hrv
  obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hur
  cases e with
  | var =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact hα₀ (hw.read hcr).1
  | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **`OuterLoansForgettable` from `outer_revealed_covered`, through any forget-free `var`-free
    read** (`reports/bc3-inv-blocker.md` §5, replacing `loanForgettable_bc`): ORC's forgettable
    ancestor `w` of the loan forgets the loan's BC view along the read
    (`Value.forgettable_descendRead`, with the bindings well formed and their fold anchors dead in
    `Γ^Ω`), hence its latest future. -/
theorem Env.OuterRevealedCovered.loanForgettable_read {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hD : D.WellFormed) (horc : Env.OuterRevealedCovered D Δ Γ Ω)
    {ad : Bool} (hwfb : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ ad)
    (hanc : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsDead (Env.hctx Γ Ω))
    {x : String} {root : Value} {Q₀ : PathElems} {e : PathElem} {R : PathElems} {y c : Value}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings) (hvis : root.VisibleAlong Q₀)
    (hry : Read root Q₀ y) (hcont : y.IsContentContainer) (hc : y.childAt e = some c)
    (hr : Read c R (.mutLoan vis ℓ α₀ α τ_f τs))
    (hnovar : ∀ P e' R' name w, R = P ++ e' :: R' → ¬ Read c P (.var name w))
    (hff : root.ForgetFreeAlong (Q₀ ++ e :: R)) (hα₀ : α₀ ∉ Γ.frozen) (hh : α₀ ∉ Ω.hidden) :
    ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α inside (latestFuture τ_f τs) := by
  obtain ⟨R₁, R₂, w, rfl, hrw, Α, inside, hfw⟩ := horc x root Q₀ e R y c
    (.mutLoan vis ℓ α₀ α τ_f τs) hmem hvis hry hcont hc hr hff (fun _ _ _ _ _ _ he => by cases he)
    ⟨α₀, by simp [Value.hardInitLfts], hα₀, hh⟩
  have hmemb := Env.mem_bindings_of_mem_outFrames hmem
  have hrw' : Read root (Q₀ ++ e :: R₁) w :=
    Read.append hry (Read.cons_iff.mpr ⟨c, hc, hrw⟩)
  have hffw : root.ForgetFreeAlong (Q₀ ++ e :: R₁ ++ R₂) := by simpa using hff
  have hww := (hwfb _ hmemb).read_at hrw' hD
  have hadw : w.AnchorsDead (Env.hctx Γ Ω) :=
    (hanc _ _ hmemb).read_forgetFree hrw' (Value.ForgetFreeAlong.left_of_append hffw)
  obtain ⟨w', hw', hw'r⟩ := Read.split hr
  cases Read.det hrw hw'
  obtain ⟨Α', inside', hfl⟩ := Value.forgettable_descendRead hD hw'r
    (Value.ForgetFreeAlong.right_of_read hffw hrw')
    (fun P e' R' name u hR hrv => hnovar (R₁ ++ P) e' R' name u (by rw [hR]; simp)
      (Read.append hrw hrv)) hww hadw hfw
  cases vis with
  | true =>
      simp only [Value.toBC] at hfl
      exact ⟨_, _, .subtype (.mutLoanRightOld (α := some α) rfl rfl (.reflOld rfl)) hfl⟩
  | false =>
      simp only [Value.toBC] at hfl
      exact ⟨_, _, hfl⟩

/-- **K4 at a give-back, through any read** (the `Read` form of `Env.giveBack_landedKillForm`):
    every mutable borrow at a structural path of the given-back value `v_f` of a give-back into an
    outer mutable loan dead in `Γ^s`, below a visible content container on a forget-free,
    `var`-free path, has its kill-form at its view. -/
theorem Env.giveBack_landedKillForm_read {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {s : Env} (hD : D.WellFormed) (horc : Env.OuterRevealedCovered D Δ K s) {ad : Bool}
    (hwfb : ∀ p ∈ s.bindings, p.2.WellFormed D Δ (Env.hctx K s) ∅ ad)
    (hanc : ∀ b v, (b, v) ∈ s.bindings → v.AnchorsDead (Env.hctx K s)) {x : String}
    {root : Value} {Q₀ : PathElems} {e : PathElem} {R : PathElems} {y c : Value} {vis : Bool}
    {ℓ : LoanId} {α₀ α_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hmem : (BC.Binder.named x, root) ∈ s.outFrames.bindings) (hvis : root.VisibleAlong Q₀)
    (hry : Read root Q₀ y) (hcont : y.IsContentContainer) (hc : y.childAt e = some c)
    (hr : Read c R (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hnovar : ∀ P e' R' name w, R = P ++ e' :: R' → ¬ Read c P (.var name w))
    (hff : root.ForgetFreeAlong (Q₀ ++ e :: R)) (hdead : BC.LftDead (Env.hctx K s) (some α₀))
    (hwfτ : (latestFuture τ_f τs).WellFormed D Δ.toBC)
    {Γs : BC.LftCtx} {Α_l : BC.LftSet} {Λ : Finset LoanId} {v_c v_f : Value}
    (hseq : subtypedValSequence D Δ Γs Α_l Λ v_c (τ_f :: τs) v_f) {RE : PathElems}
    {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hRE : v_f.StructAlong RE) (hrE : Read v_f RE (.mutBorrow ℓ' β₀ β σ_0 σ w)) :
    HasType D Δ ((Env.hctx K s).killOpt β) ∅ w σ := by
  have hnl : α₀ ∉ (Env.hctx K s).live := by
    cases hdead with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq h => cases hα_eq; exact h
  have hfz : α₀ ∉ K.frozen := fun h =>
    hnl ((Env.hctx K s).frozenLive (Env.frozen_subset_hctx K s h))
  have hh : α₀ ∉ s.hidden := fun h => hnl ((Env.hctx_live_mem_iff K s α₀).mpr (.inr h))
  obtain ⟨Α, inside, hf⟩ := horc.loanForgettable_read hD hwfb hanc hmem hvis hry hcont hc hr
    hnovar hff hfz hh
  exact Env.landedKillForm_struct hD hseq hRE hrE hf hwfτ (BC.Ctx.Le.refl _)

/-- **K4 at a structural give-back into a non-visible outer mutable loan, with E1 proved**
    (the `Read` form of `Env.k4_landedKillForm`, without `Env.OuterNonFrozenLoanUnderCover` and
    without the `ReorgInvariant` and `ClosedCycles` premises): the fold anchors of the bindings are
    dead in `Ξ` (`hanc`; at a moving step, `hidden_wf_end`'s `AnchorsDead` with
    `Ξ = Γ₀.kill A₀ ^ s`). -/
theorem Env.k4_landedKillForm_read {D : BC.DeclCtx} {Δ : TyVarCtx} {K Ξ : BC.LftCtx} {s : Env}
    (hD : D.WellFormed) (horc : Env.OuterRevealedCovered D Δ K s) (hW : Env.hctx K s = Ξ)
    (hwfs : Env.WellFormed D Δ Ξ s true)
    (hanc : ∀ b v, (b, v) ∈ s.bindings → v.AnchorsDead Ξ) {Γ₀ : BC.LftCtx}
    (hvf : Env.VarPayloadsFrozen Γ₀ s) {π_l : Path} {x : String} {root : Value}
    (hb : s.bindings[π_l.pos]? = some (.named x, root)) (hout : s.OutsideCurFrame π_l)
    (hff : root.ForgetFreeAlong π_l.projs) (hnv : ¬ root.VisibleAlong π_l.projs)
    {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hrl : EnvRead s π_l (.mutLoan vis ℓ α₀ α_l τ_f τs)) (hα₀f : α₀ ∉ Γ₀.frozen)
    (hdead : BC.LftDead Ξ (some α₀)) {Γs : BC.LftCtx} {Α_l : BC.LftSet} {Λ : Finset LoanId}
    {v_c v_f : Value} (hseq : subtypedValSequence D Δ Γs Α_l Λ v_c (τ_f :: τs) v_f)
    {RE : PathElems} {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty}
    {w : Value} (hRE : v_f.StructAlong RE) (hrE : Read v_f RE (.mutBorrow ℓ' β₀ β σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β) ∅ w σ := by
  subst hW
  have hmem : (BC.Binder.named x, root) ∈ s.outFrames.bindings := by
    have hget' := hb
    unfold Env.OutsideCurFrame at hout
    rw [s.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hget'
    rw [Env.outFrames_bindings]
    exact List.mem_of_getElem? hget'
  have hr : Read root π_l.projs (.mutLoan vis ℓ α₀ α_l τ_f τs) := by
    cases hrl with
    | base hl hrd =>
        have hlk : s.lookup π_l.pos = some root := by simp [Env.lookup, hb]
        rw [hlk] at hl
        cases hl
        exact hrd
  have hwfb : ∀ p ∈ s.bindings, p.2.WellFormed D Δ (Env.hctx K s) ∅ true := by
    intro p hp
    simpa only [Env.hctx_idem] using hwfs.bindingsWf p hp
  obtain ⟨Q₀, e, R, y, c, hQ, hvis, hry, hcont, hc, hrc, hnovar⟩ :=
    Env.outerNonFrozenLoan_underCover hvf hmem
      (fun P T n σs vs V hrv =>
        ((hwfb _ (Env.mem_bindings_of_mem_outFrames hmem)).read_at hrv hD).variants_lt_length_ksb)
      hr hff hα₀f hnv
  have hwl : (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC.WellFormed D Δ.toBC :=
    (((hwfb _ (Env.mem_bindings_of_mem_outFrames hmem)).read_at hr hD).weak hD).toBCWF
  have hwτ : (latestFuture τ_f τs).WellFormed D Δ.toBC := by
    cases vis with
    | true =>
        simp only [Value.toBC] at hwl
        exact (BC.Ty.WellFormed.mutLoan_iff.mp hwl).1
    | false =>
        simp only [Value.toBC] at hwl
        exact hwl
  rw [hQ] at hff
  exact Env.giveBack_landedKillForm_read hD horc hwfb hanc hmem hvis hry hcont hc hrc hnovar hff
    hdead hwτ hseq hRE hrE

end BorrowCheck.LLBCA

end
