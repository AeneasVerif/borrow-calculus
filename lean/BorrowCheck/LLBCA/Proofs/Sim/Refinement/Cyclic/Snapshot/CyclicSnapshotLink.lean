module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotRealize
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedSnapErasePol
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMonoPos
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportPol
public import BorrowCheck.Tactics.Termination

@[expose] public section

/-!
# The snapshot comparison as a link (`±Γ`)

`CyclicRepr.toBC_subtype_empty` reads the decrease `w ≤ v` of a cyclic representation at `∘`,
from the `∘` facts of `CyclicRepr` and `CyclicRepr.OrdinaryBases`. Its link reading (at the
protection context `Γ` of the representation, `±Γ`) needs the same facts at `±Γ`: they are
collected, node by node, in `CyclicRepr.LinkBases`. The snapshot pass produces them from the
`±Γ` facts of the invariant (`Value.SnapshotBounds`).
-/

namespace BorrowCheck.LLBCA

/-- The `±Γ` facts at the view-carrying nodes of a cyclic representation `x ↦ y`, by the shape
    of the new node `y`: the latest views of its future-view sequences lie below the old ones, so
    do the annotations of its activated reservations and the current view of its shared borrow.
    Every other new node is unconstrained. Proof-only. -/
def CyclicRepr.NodeView (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (x : Value) :
    Value → Prop
  | .mutLoan _ _ _ _ τ'_f τs' => ∀ {vis ℓ α₀ α τ_f τs}, x = .mutLoan vis ℓ α₀ α τ_f τs →
      SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (latestFuture τ'_f τs') (latestFuture τ_f τs)
  | .virtualMutLoan _ _ _ τ'_f τs' => ∀ {α₀ α c τ_f τs}, x = .virtualMutLoan α₀ α c τ_f τs →
      SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (latestFuture τ'_f τs') (latestFuture τ_f τs)
  | .cyclicMutLoan _ _ _ _ τ'_f τs' => ∀ {vis ℓ Α_c α τ_f τs},
      x = .cyclicMutLoan vis ℓ Α_c α τ_f τs →
      SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (latestFuture τ'_f τs') (latestFuture τ_f τs)
  | .resLoan _ _ _ _ _ _ _ _ _ f' ts' => ∀ {res ℓ α₀ α p c vis β₀ β f ts},
      x = .resLoan res ℓ α₀ α p c vis β₀ β f ts →
      SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (latestFuture f' ts') (latestFuture f ts)
  | .cyclicResLoan _ _ _ _ _ f' ts' _ => ∀ {vis ℓ Α_c β₀ β f ts c},
      x = .cyclicResLoan vis ℓ Α_c β₀ β f ts c →
      SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (latestFuture f' ts') (latestFuture f ts)
  | .resBorrow _ _ _ _ p' ts' _ _ _ _ => ∀ {res ℓ α₀ α p ts β₀ β f₀ f},
      x = .resBorrow res ℓ α₀ α p ts β₀ β f₀ f →
      SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (latestFuture p' ts') (latestFuture p ts)
  | .cyclicResBorrow _ _ _ _ _ _ p' ts' => ∀ {ℓ Α_c β₀ β f₀ f p ts},
      x = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts →
      SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (latestFuture p' ts') (latestFuture p ts)
  | .activatedResLoan _ _ _ _ f' _ => ∀ {α p c β f u}, x = .activatedResLoan α p c β f u →
      SubtypeGhostPol D Δ Γ (.pm Γ) ∅ f' f
  | .activatedResBorrow _ p' _ _ _ => ∀ {α p β f u}, x = .activatedResBorrow α p β f u →
      SubtypeGhostPol D Δ Γ (.pm Γ) ∅ p' p
  | .shrBorrow _ _ _ _ τ' => ∀ {ℓ α₀ τ₀ α τ}, x = .shrBorrow ℓ α₀ τ₀ α τ →
      SharedSubtypeMixed D Δ Γ Γ.ghosts (.pm Γ) τ' τ
  | _ => True

/-- The `±Γ` facts at one node of a cyclic representation `x ↦ y`: those of the view-carrying
    nodes (`CyclicRepr.NodeView`), and, at an abstract ADT `x`, the image of the new node lies
    below the abstract one. Proof-only. -/
def CyclicRepr.NodeLink (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (x y : Value) :
    Prop :=
  CyclicRepr.NodeView D Δ Γ x y ∧
    ∀ {T n αs τs cs}, x = .adt T n false αs τs cs →
      SubtypeGhostPol D Δ Γ (.pm Γ) ∅ y.toBC x.toBC

/-- The `±Γ` facts of a cyclic representation `v ↦ w`, at every pair of nodes at the same
    path (`CyclicRepr.NodeLink`). Proof-only. -/
def CyclicRepr.LinkBases (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (v w : Value) :
    Prop :=
  ∀ ⦃P : PathElems⦄ ⦃x y : Value⦄, Read v P x → Read w P y → CyclicRepr.NodeLink D Δ Γ x y

theorem CyclicRepr.LinkBases.root {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {v w : Value} (h : CyclicRepr.LinkBases D Δ Γ v w) : CyclicRepr.NodeLink D Δ Γ v w :=
  h (.base rfl rfl) (.base rfl rfl)

theorem CyclicRepr.LinkBases.subread {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {v w c d : Value} {P : PathElems} (h : CyclicRepr.LinkBases D Δ Γ v w)
    (hc : Read v P c) (hd : Read w P d) : CyclicRepr.LinkBases D Δ Γ c d :=
  fun _ _ _ hx hy => h (hc.append hx) (hd.append hy)

/-- A realization step of the new node keeps its view facts: it only lowers views by erasures. -/
theorem CyclicRepr.NodeView.realized {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Γ' : BC.LftCtx} {x y₀ y : Value} (hn : CyclicRepr.NodeView D Δ Γ x y₀)
    (h : Value.Realized D Γ' y₀ y) : CyclicRepr.NodeView D Δ Γ x y := by
  cases h with
  | refl he =>
      subst he
      exact hn
  | tuple hv hw | box hv hw | fakeMutLoan hv hw | mutBorrow hv hw | shrLoan hv hw | adt hv hw
  | ifThenElse hv hw =>
      subst hw
      trivial
  | mutLoan hv hw hs | virtualMutLoan hv hw hs | cyclicMutLoan hv hw hs | resLoan hv hw _ hs
  | cyclicResLoan hv hw hs | resBorrow hv hw hs | cyclicResBorrow hv hw hs =>
      subst hv hw
      exact fun hx =>
        (SubtypeMixed.of_bc_le_any (hs.le Δ.toBC Γ.toLftCtx ∅) (BC.Ctx.Le.refl _)).transRule
          (hn hx)
  | activatedResLoan hv hw hs | activatedResBorrow hv hw hs =>
      subst hv hw
      exact fun hx =>
        (SubtypeMixed.of_bc_le_any (hs.le Δ.toBC Γ.toLftCtx ∅) (BC.Ctx.Le.refl _)).transRule
          (hn hx)

theorem CyclicRepr.NodeLink.realized {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Γ' : BC.LftCtx} {x y₀ y : Value} (hn : CyclicRepr.NodeLink D Δ Γ x y₀)
    (h : Value.Realized D Γ' y₀ y) : CyclicRepr.NodeLink D Δ Γ x y :=
  ⟨hn.1.realized h, fun hx =>
    (SubtypeMixed.of_bc_le_any (h.toBC_le Δ.toBC Γ.toLftCtx ∅) (BC.Ctx.Le.refl _)).transRule
      (hn.2 hx)⟩

/-- Realizing the target of a cyclic representation keeps its `±Γ` facts. -/
theorem CyclicRepr.LinkBases.realized {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Γ' : BC.LftCtx} {v s d : Value} (hb : CyclicRepr.LinkBases D Δ Γ v s)
    (h : Value.Realized D Γ' s d) : CyclicRepr.LinkBases D Δ Γ v d := by
  intro P x y hx hy
  obtain ⟨y₀, hy₀, hrel⟩ := h.read_back hy
  exact (hb hx hy₀).realized hrel

/-- The `±Γ` facts follow from the facts at the root and the facts of the children. -/
theorem CyclicRepr.LinkBases.of_childAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {v w : Value} (hroot : CyclicRepr.NodeLink D Δ Γ v w)
    (hchild : ∀ e c, v.childAt e = some c →
      ∃ d, w.childAt e = some d ∧ CyclicRepr.LinkBases D Δ Γ c d) :
    CyclicRepr.LinkBases D Δ Γ v w := by
  intro P x y hx hy
  cases P with
  | nil =>
      have hxe := hx.det (.base rfl rfl)
      have hye := hy.det (.base rfl rfl)
      subst hxe hye
      exact hroot
  | cons e P =>
      obtain ⟨c, hc, hx⟩ := Read.cons_iff.mp hx
      obtain ⟨d', hd', hy⟩ := Read.cons_iff.mp hy
      obtain ⟨d, hdc, hb⟩ := hchild e c hc
      rw [hdc] at hd'
      cases hd'
      exact hb hx hy

/-- **The snapshot comparison as a link** (index-free, at the protection context `Γ` of the
    representation): the port of `CyclicRepr.toBC_subtype_empty` to `±Γ`, its `∘` facts replaced
    by the `±Γ` facts of `CyclicRepr.LinkBases`. -/
theorem CyclicRepr.toBC_link_empty
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {v w : Value}
    (h : CyclicRepr D Δ Γ v w)
    (hb : CyclicRepr.LinkBases D Δ Γ v w) :
    SubtypeGhostPol D Δ Γ (.pm Γ) ∅ w.toBC v.toBC := by
  have hroot := hb.root
  cases v with
  | ifThenElse s b c τ_i_0 τ =>
      obtain ⟨d, τ', rfl, hτ, hr⟩ := h.invert
      have hb' := hb.subread (.ifThenElse rfl rfl (.base rfl rfl))
        (.ifThenElse rfl rfl (.base rfl rfl))
      have hc := hr.toBC_link_empty hb'
      obtain ⟨F, hF⟩ := hτ
      have hτ' : SubtypeGhostPol D Δ Γ (.pm Γ) ∅ τ' τ :=
        SubtypeMixed.of_bc_le_any (hF.le Γ.toLftCtx ∅) (BC.Ctx.Le.refl _)
      simp only [Value.toBC]
      cases b with
      | false => exact .ifThenElse rfl rfl hτ' hc
      | true => exact .ifThenElse rfl rfl hc hτ'
  | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
      obtain ⟨d, ts', rfl, -, hr⟩ := h.invert
      have hx : SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (latestFuture f ts') (latestFuture f ts) :=
        hroot.1 rfl
      cases res with
      | false =>
          cases vis with
          | false =>
              simp only [Value.toBC]
              exact hx
          | true =>
              simp only [Value.toBC]
              exact .mutLoan rfl rfl (.refl rfl) hx
      | true =>
          have hb' := hb.subread (Read.resLoan rfl rfl (.base rfl rfl))
            (Read.resLoan rfl rfl (.base rfl rfl))
          have hc := hr.toBC_link_empty hb'
          simp only [Value.toBC]
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) hc.of_empty_alpha_pol hx
  | resBorrow res ℓ a₀ α p ts b₀ β f =>
      obtain ⟨ts', rfl, -⟩ := h.invert
      have hl : SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (latestFuture p ts') (latestFuture p ts) :=
        hroot.1 rfl
      cases res with
      | false =>
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hl.of_empty_alpha_pol
      | true =>
          simp only [Value.toBC]
          exact .resBorrow (α := some _) (α' := some _) rfl rfl (.refl rfl) (.refl rfl)
            hl.of_empty_alpha_pol (.refl rfl)
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      obtain ⟨p', ts', rfl, -, -⟩ := h.invert
      have hl : SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (latestFuture p' ts') (latestFuture p ts) :=
        hroot.1 rfl
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hl.of_empty_alpha_pol
  | activatedResLoan α p c β f v =>
      obtain ⟨d, f', rfl, -, hr⟩ := h.invert
      have hf : SubtypeGhostPol D Δ Γ (.pm Γ) ∅ f' f := hroot.1 rfl
      simp only [Value.toBC]
      exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl) hf
  | activatedResBorrow =>
      obtain ⟨d, p', rfl, -, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
        (SubtypeMixed.of_empty_alpha_pol (hroot.1 rfl)) (.refl rfl)
  | cyclicResLoan vis ℓ Α_c b₀ β f ts c =>
      obtain ⟨d, ts', rfl, -, hr⟩ := h.invert
      have hx : SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (latestFuture f ts') (latestFuture f ts) :=
        hroot.1 rfl
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact hx
      | true =>
          simp only [Value.toBC]
          exact .mutLoan (α := some _) (β := some _) rfl rfl (.refl rfl) hx
  | lit l =>
      rw [h.invert]
      exact .refl rfl
  | fnPtr f τs τ_fn =>
      rw [h.invert]
      exact .refl rfl
  | mutLoan vis ℓ α₀ α τ_f τs =>
      obtain ⟨τs', rfl, -⟩ := h.invert
      have hx : SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (latestFuture τ_f τs') (latestFuture τ_f τs) :=
        hroot.1 rfl
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact hx
      | true =>
          simp only [Value.toBC]
          exact .mutLoan (α := some _) (β := some _) rfl rfl (.refl rfl) hx
  | var name c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .refl rfl
  | shrBorrow ℓ α₀ τ₀ α τ =>
      obtain ⟨σ, rfl, -⟩ := h.invert
      have hs : SharedSubtypeMixed D Δ Γ Γ.ghosts (.pm Γ) σ τ := hroot.1 rfl
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.refl rfl) hs
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .refl rfl
  | virtualMutLoan α₀ α c τ_f τs =>
      obtain ⟨d, τs', rfl, -, hr⟩ := h.invert
      have hx : SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (latestFuture τ_f τs') (latestFuture τ_f τs) :=
        hroot.1 rfl
      simp only [Value.toBC]
      exact .mutLoan (α := some _) (β := some _) rfl rfl (.refl rfl) hx
  | deadMutBorrow α τ_p τ_c c | deadShrBorrow α τ c | bot c τ =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      simp only [Value.toBC]
      exact .refl rfl
  | box c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (Read.derefBox rfl rfl (.base rfl rfl))
        (Read.derefBox rfl rfl (.base rfl rfl))
      simp only [Value.toBC]
      exact .box rfl rfl (hr.toBC_link_empty hb')
  | mutBorrow ℓ α₀ α τ c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl))
        (Read.derefMutBorrow rfl rfl (.base rfl rfl))
      have hc := hr.toBC_link_empty hb'
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hc.of_empty_alpha_pol
  | fakeMutLoan α c =>
      obtain ⟨d, rfl, hr⟩ := h.invert
      have hb' := hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl))
        (Read.fakeMutLoan rfl rfl (.base rfl rfl))
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.refl rfl) (hr.toBC_link_empty hb')
  | shrLoan vis ℓ α c =>
      obtain ⟨vis', d, rfl, hvis, hr⟩ := h.invert
      have hb' := hb.subread (Read.shrLoan rfl rfl (.base rfl rfl))
        (Read.shrLoan rfl rfl (.base rfl rfl))
      have hc := hr.toBC_link_empty hb'
      cases vis with
      | false =>
          have hvis' : vis' = false := by
            rcases hvis with h | h
            · exact h
            · exact h
          subst hvis'
          simp only [Value.toBC]
          exact hc
      | true =>
          cases vis' with
          | false =>
              simp only [Value.toBC]
              exact .shrLoanRight rfl rfl hc.of_empty_alpha_pol
          | true =>
              simp only [Value.toBC]
              exact .shrLoan rfl rfl (.refl rfl) hc.of_empty_alpha_pol
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      obtain ⟨σ, σs, rfl, -, -⟩ := h.invert
      have hl : SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (latestFuture σ σs) (latestFuture τ_f τs) :=
        hroot.1 rfl
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact hl
      | true =>
          simp only [Value.toBC]
          exact .mutLoan rfl rfl (.refl rfl) hl
  | tuple cs =>
      obtain ⟨ds, rfl, hr⟩ := h.invert
      have hlen := hr.forall₂.length_eq
      simp only [Value.toBC]
      refine .tuple rfl rfl (by simp [hlen]) ?_
      intro i hi
      have hi' : i < ds.length := by simpa using hi
      have hi₀ : i < cs.length := by omega
      have hb' := hb.subread
        (Read.fieldTuple rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
        (Read.fieldTuple rfl (List.getElem?_eq_getElem hi') rfl (.base rfl rfl))
      have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
      simpa only [List.getElem_map, List.get_eq_getElem] using
        (hr.forall₂.get hi₀ hi').toBC_link_empty hb'
  | adt T c cons αs τs cs =>
      obtain ⟨cons', αs', ds, rfl, hflag, hr⟩ := h.invert
      have hlen := hr.forall₂.length_eq
      cases cons with
      | true =>
          have hflag' : cons' = true := by
            rcases hflag with ⟨he, _⟩ | ⟨he, _⟩
            · exact he
            · cases he
          subst cons'
          simp only [Value.toBC]
          refine .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp [hlen]) ?_
          intro i hi
          have hi' : i < ds.length := by simpa using hi
          have hi₀ : i < cs.length := by simpa [hlen] using hi
          have hb' := hb.subread
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hi₀) rfl (.base rfl rfl))
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hi') rfl (.base rfl rfl))
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi₀)
          simpa only [List.getElem_map, List.get_eq_getElem] using
            (hr.forall₂.get hi₀ hi').toBC_link_empty hb'
      | false => exact hroot.2 rfl
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

/-- `CyclicRepr.toBC_link_empty` read in a weakening `Γ'` of `Γ` with fewer ghosts `G ⊆ Γ.ghosts`
    (e.g. `kill(Γ, α)` for the payload of a virtual mutable loan), still protected in `Γ`, at any
    enclosing shared-loan set. -/
theorem CyclicRepr.toBC_link_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx} {G : Finset Lifetime}
    {Α : BC.LftSet} {v w : Value}
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet Γ.ghosts) (Γ'.toLftCtx.killSet G))
    (hG : G ⊆ Γ.ghosts)
    (h : CyclicRepr D Δ Γ v w) (hb : CyclicRepr.LinkBases D Δ Γ v w) :
    SubtypeMixed D Δ Γ' G (.pm Γ) Α w.toBC v.toBC :=
  (h.toBC_link_empty hb).transport_pol hΓ hK (AlphaRetargetIn.empty _ _)
    ⟨Γ, rfl, ProtT.refl_sub hG, hG, AnchorT.refl _⟩

/-- `subtypeSequence.mem_subtype` as a link: the steps of a future-view sequence are read at
    `±Γ`, so the base lies below every view at `±Γ`. -/
theorem subtypeSequence.mem_subtypePm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {τ_f : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    {τ : BC.Value} (hτ : τ ∈ τ_f :: τs) :
    SubtypeGhostPol D Δ Γ (.pm Γ) Α τ_f τ := by
  induction τs generalizing τ_f with
  | nil =>
      simp at hτ
      subst τ
      exact .refl rfl
  | cons τ₁ τs ih =>
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact .refl rfl
      · exact SubtypeMixed.transRule hseq.1 (ih hseq.2 hτ)

/-! ### Oracles with `±Γ` residuals -/

/-- **Erasure oracle with `±Γ` residuals**: `SubtypeMixed.exists_snapErasure_oracle` whose
    erasures also lie below the target at `±Γ` whenever the relaxation is a link (`±Γ`), by the
    erasure pullback at `±Γ` (`SubtypeMixed.erasure_pullbackRecPol`). -/
theorem SubtypeMixed.exists_snapErasure_oraclePm {D : BC.DeclCtx} (hD : D.WellFormed)
    (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) :
    ∃ E : BC.LftSet → BC.Value → BC.Value → BC.Value,
      (∀ F x y, BC.SnapErasure D Γ F x (E F x y)) ∧
      (∀ F x y, SubtypeMixed D Δ Γ Γ.ghosts .circ F x y → x.WellFormedL D Δ.toBC → x.Closed →
        SubtypeGhost D Δ Γ ∅ (E F x y) y) ∧
      ∀ F x y, SubtypeMixed D Δ Γ Γ.ghosts (.pm Γ) F x y → x.WellFormedL D Δ.toBC →
        x.Closed → SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (E F x y) y := by
  classical
  have h : ∀ (F : BC.LftSet) (x y : BC.Value), ∃ e, BC.SnapErasure D Γ F x e ∧
      (SubtypeMixed D Δ Γ Γ.ghosts .circ F x y → x.WellFormedL D Δ.toBC → x.Closed →
        SubtypeGhost D Δ Γ ∅ e y) ∧
      (SubtypeMixed D Δ Γ Γ.ghosts (.pm Γ) F x y → x.WellFormedL D Δ.toBC → x.Closed →
        SubtypeGhostPol D Δ Γ (.pm Γ) ∅ e y) := by
    intro F x y
    by_cases hpm : SubtypeMixed D Δ Γ Γ.ghosts (.pm Γ) F x y ∧ x.WellFormedL D Δ.toBC ∧ x.Closed
    · obtain ⟨e, he, hle⟩ := hpm.1.erasure_pullbackRecPol hD (BC.PullPol.pm Γ) hpm.2.1 hpm.2.2
        (fun a ha => Or.inl (BC.SnapErasure.subsumed_self a ha)) .refl
      exact ⟨e, he, fun _ _ _ => hle.pkill, fun _ _ _ => hle⟩
    · by_cases hs : SubtypeMixed D Δ Γ Γ.ghosts .circ F x y ∧ x.WellFormedL D Δ.toBC ∧ x.Closed
      · obtain ⟨e, he, hle⟩ := hs.1.guidedErasure_selfRec hD hs.2.1 hs.2.2
        exact ⟨e, he, fun _ _ _ => hle, fun h₁ h₂ h₃ => (hpm ⟨h₁, h₂, h₃⟩).elim⟩
      · exact ⟨x, .refl, fun h₁ h₂ h₃ => (hs ⟨h₁, h₂, h₃⟩).elim,
          fun h₁ h₂ h₃ => (hpm ⟨h₁, h₂, h₃⟩).elim⟩
  choose E hE using h
  exact ⟨E, fun F x y => (hE F x y).1, fun F x y => (hE F x y).2.1,
    fun F x y => (hE F x y).2.2⟩

/-- **Realization oracle with `±Γ` residuals**: `Value.exists_realize_oracle` whose
    realizations also lie below the field type at `±Γ` whenever the snapshot is typed against it
    by a link (`±Γ`): the realized erasure is chosen by the erasure pullback at `±Γ`, and the
    realization lies below it in BC. -/
theorem Value.exists_realize_oraclePm {D : BC.DeclCtx} (hD : D.WellFormed) (Δ : TyVarCtx)
    (Γ : LftCtx) :
    ∃ R : BC.LftSet → String → Nat → List (Option Lifetime) → List BC.Value → Nat → Value →
        Value,
      (∀ A T n αs τs k s, Value.Realized D Γ s (R A T n αs τs k s)) ∧
      (∀ A T T_d n αs τs k s φ, D.HasTypeDecl T T_d → (T_d.fieldTypes n αs τs)[k]? = some φ →
        s.WellFormed D Δ Γ A true → s.Exposed → SubtypeMixed D Δ Γ Γ.ghosts .circ A s.toBC φ →
        s.toBC.LCv [] → φ.LCv [] →
        SubtypeGhost D Δ Γ ∅ (R A T n αs τs k s).toBC φ ∧
          (R A T n αs τs k s).WellFormed D Δ Γ A true) ∧
      ∀ A T T_d n αs τs k s φ, D.HasTypeDecl T T_d → (T_d.fieldTypes n αs τs)[k]? = some φ →
        s.WellFormed D Δ Γ A true → s.Exposed →
        SubtypeMixed D Δ Γ Γ.ghosts (.pm Γ) A s.toBC φ →
        SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (R A T n αs τs k s).toBC φ := by
  classical
  have h : ∀ (A : BC.LftSet) (T : String) (n : Nat) (αs : List (Option Lifetime))
      (τs : List BC.Value) (k : Nat) (s : Value), ∃ d, Value.Realized D Γ s d ∧
        (∀ T_d φ, D.HasTypeDecl T T_d → (T_d.fieldTypes n αs τs)[k]? = some φ →
          s.WellFormed D Δ Γ A true → s.Exposed → SubtypeMixed D Δ Γ Γ.ghosts .circ A s.toBC φ →
          s.toBC.LCv [] → φ.LCv [] →
          SubtypeGhost D Δ Γ ∅ d.toBC φ ∧ d.WellFormed D Δ Γ A true) ∧
        ∀ T_d φ, D.HasTypeDecl T T_d → (T_d.fieldTypes n αs τs)[k]? = some φ →
          s.WellFormed D Δ Γ A true → s.Exposed →
          SubtypeMixed D Δ Γ Γ.ghosts (.pm Γ) A s.toBC φ →
          SubtypeGhostPol D Δ Γ (.pm Γ) ∅ d.toBC φ := by
    intro A T n αs τs k s
    by_cases hpm : ∃ T_d φ, D.HasTypeDecl T T_d ∧ (T_d.fieldTypes n αs τs)[k]? = some φ ∧
        s.WellFormed D Δ Γ A true ∧ s.Exposed ∧
        SubtypeMixed D Δ Γ Γ.ghosts (.pm Γ) A s.toBC φ
    · obtain ⟨T_d, φ, hT, hφ, hs, hx, hle⟩ := hpm
      obtain ⟨e, he, hel⟩ := hle.erasure_pullbackRecPol hD (BC.PullPol.pm Γ) hs.toBC
        (hs.weak hD).toBC_closed (fun a ha => Or.inl (BC.SnapErasure.subsumed_self a ha)) .refl
      obtain ⟨d, hr, hde, hdw⟩ := s.exists_realize hD hs hx BC.AlphaRetarget.same he
      have hdl : SubtypeGhostPol D Δ Γ (.pm Γ) ∅ d.toBC φ :=
        (SubtypeMixed.of_bc_le_any hde (BC.Ctx.Le.refl _)).transRule hel
      refine ⟨d, hr, ?_, ?_⟩
      · intro T_d' φ' hT' hφ' _ _ _ _ _
        have hTd : T_d' = T_d := Option.some.inj (hT'.symm.trans hT)
        subst hTd
        have hφe : φ' = φ := Option.some.inj (hφ'.symm.trans hφ)
        subst hφe
        exact ⟨hdl.pkill, hdw⟩
      · intro T_d' φ' hT' hφ' _ _ _
        have hTd : T_d' = T_d := Option.some.inj (hT'.symm.trans hT)
        subst hTd
        have hφe : φ' = φ := Option.some.inj (hφ'.symm.trans hφ)
        subst hφe
        exact hdl
    · obtain ⟨R, hR, hRle⟩ := Value.exists_realize_oracle hD Δ Γ
      refine ⟨R A T n αs τs k s, hR A T n αs τs k s, ?_, ?_⟩
      · intro T_d φ hT hφ hs hx hle hl₀ hl₁
        exact hRle A T T_d n αs τs k s φ hT hφ hs hx hle hl₀ hl₁
      · intro T_d φ hT hφ hs hx hle
        exact (hpm ⟨T_d, φ, hT, hφ, hs, hx, hle⟩).elim
  choose R hR using h
  exact ⟨R, fun A T n αs τs k s => (hR A T n αs τs k s).1,
    fun A T T_d n αs τs k s φ hT hφ hs hx hle hl₀ hl₁ =>
      (hR A T n αs τs k s).2.1 T_d φ hT hφ hs hx hle hl₀ hl₁,
    fun A T T_d n αs τs k s φ hT hφ hs hx hle =>
      (hR A T n αs τs k s).2.2 T_d φ hT hφ hs hx hle⟩

end BorrowCheck.LLBCA

end
