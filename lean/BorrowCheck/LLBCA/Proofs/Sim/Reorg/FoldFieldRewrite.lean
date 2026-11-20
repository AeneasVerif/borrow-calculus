module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLeafStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapVShared
public import BorrowCheck.LLBCA.Proofs.Typing.ActRealizedDefs269

/-!
# Rewriting a node of a folded field by an LLBCα subtyping (proof layer)

Round 43 (`reports/bc3-w1-r43.md`; F6″ WP-3, `reports/bc3-design-f6b.md` §9.1 D3). The three
realization steps of the landing pass (the VML wrap `Env.FoldWrapVStep₀`, the in-place activation
`Env.FoldResFlipStep` and the ARL wrap `Env.FoldArlWrapStep`) rewrite one node `N`, read at the
loan spine `P` of the field `k` of a folded value `K` (at the folded spine `Q` of a named binding
of the current frame), into a node `u` with `N ≤ u` at `N`'s index, and re-check the new field
against `K`'s field type. `Env.foldFieldRewrite_reorg` shows that such a rewrite is a
`Reorg-Subtype` keeping the structural invariants and `toBC`, given the local facts on `u`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **A rewrite of a node of a folded field is a `Reorg-Subtype`** keeping the structural
    invariants and the BC view: the LLBCα subtyping `N ≤ u` at `N`'s index (`hleaf`) lifts along
    the loan spine `P` to the field and, the field re-checked (`hre`), to the folded value and the
    binding (whose BC view is kept: a folded value's view ignores its fields). `u` is well formed
    and valid at `N`'s position, its borrows are `N`'s (`hxr`), and its fold anchors are kept
    (`hanc`, knowing that `N`'s anchors are dead: `N` lies below a folded value). -/
theorem Env.foldFieldRewrite_reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles) {i : Nat} {x : String} {root out : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {N u f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N) (hwP : Write vs[k] P u f')
    (hleaf : ∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ N u)
    (hxwf : u.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hxal : u.AllValidLifetimes (Env.hctx Γ Ω))
    (hxr : ∀ {R : PathElems} {y : Value}, Read u R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y)
    (hanc : (∀ Γa : BC.LftCtx, N.AnchorsDead Γa) → ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa))
    (hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.WellFormedAndLive D Δ Γ (Ω.update i out) ∧
      (Ω.update i out).BorrowDepAcyclic ∧ (Ω.update i out).ClosedCycles ∧
      (Ω.update i out).toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings ∧
      (Ω.update i out).hidden = Ω.hidden ∧ (Ω.update i out).anchors = Ω.anchors := by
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
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  -- the field: the LLBCα subtyping lifted along the loan spine, and well-formedness
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h => by cases h) hwff hrN hwP
      (hrf.loanSet_subset.trans hΛ') fun Λ'' _ => hleaf Λ''
  have hwff' : f'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hxwf
  have hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt ζ) ΑK f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] :=
    fun T_d hT hk' => ⟨.trans (BC.Compat.symm
      (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwff.weak hD)).2) (hfield T_d hT hk').1,
      hre T_d hT hk'⟩
  obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField (Λ := Ω.loanSet) hwfK hk hfty
    hwff' hsubf
  -- the root
  have hto : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := Value.toBC_wrapFoldedField k _
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      (Value.WellFormed.replaceFoldedField (Λ := Λ') hwfK hk hfty hwff'
        fun Λ'' h => hsubf Λ'' (hΛ'.trans h)).2) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hwfK'
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AllValidLifetimes Γh :=
    halRoot.read hrK
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅⟩ := halK
  have half : vs[k].AllValidLifetimes Γh := Values.AllValidLifetimes.getElem_wvs ha₅ k hk
  have half' : f'.AllValidLifetimes Γh := half.write hwP hxal
  have halOut := halRoot.write hwK
    (show (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).AllValidLifetimes Γh from
      ⟨ha₁, ha₂, ha₃, ha₄, Values.AllValidLifetimes.set_wvs half' ha₅ k⟩)
  -- linkage
  have hmbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).MutBorrowLinked D Δ Γh Ω :=
    hwf.mutBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hsbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).SharedBorrowLinked D Δ Γh Ω :=
    hwf.sharedBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hmbf : vs[k].MutBorrowLinked D Δ Γh Ω := hwf.mutBorrowLinked_hctx_of_envRead hrf
  have hsbf : vs[k].SharedBorrowLinked D Δ Γh Ω := hwf.sharedBorrowLinked_hctx_of_envRead hrf
  have hmbc : u.MutBorrowLinked D Δ Γh Ω := fun hr => by
    rcases hxr hr with ⟨hn, -⟩ | ⟨R, hR⟩
    · exact absurd rfl (hn _ _ _ _ _ _)
    · exact hmbf (hrN.append hR)
  have hsbc : u.SharedBorrowLinked D Δ Γh Ω := fun hr => by
    rcases hxr hr with ⟨-, hn⟩ | ⟨R, hR⟩
    · exact absurd rfl (hn _ _ _ _ _)
    · exact hsbf (hrN.append hR)
  have hmbf' : f'.MutBorrowLinked D Δ Γh Ω := hwP.mutBorrowLinked hmbf hmbc
  have hsbf' : f'.SharedBorrowLinked D Δ Γh Ω := hwP.sharedBorrowLinked hsbf hsbc
  have hmbK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).MutBorrowLinked
      D Δ Γh Ω := fun hr => by
    rcases Read.of_replaceFoldedField hk hr (fun _ _ _ _ _ _ _ _ _ h => by cases h) with
      ⟨Q', hQ'⟩ | ⟨R, hR⟩
    · exact hmbK hQ'
    · exact hmbf' hR
  have hsbK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).SharedBorrowLinked
      D Δ Γh Ω := fun hr => by
    rcases Read.of_replaceFoldedField hk hr (fun _ _ _ _ _ _ _ _ _ h => by cases h) with
      ⟨Q', hQ'⟩ | ⟨R, hR⟩
    · exact hsbK hQ'
    · exact hsbf' hR
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwK.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead) hmbK'
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwK.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead) hsbK'
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, (Value.LoanSpineAlong.foldedSpine P hP).var_bot_not_mem.2⟩
  have hAD : ∀ Γa : BC.LftCtx, N.AnchorsDead Γa := fun _ =>
    Read.anchorsDead_of_binding hhw hmem
      (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)) hbot
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwK.anchors_of_anchors hrK
      (Value.anchors_setField hk (hwP.anchors_of_anchors hrN (hanc hAD)))))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs, Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- **The structural re-check of a folded field** (as in `Env.FoldWrapVStepM.of_killTyped`): the
    field typing of the folded value `K` inverts along the structural path `P` of its field `k`
    (`BC.SubtypeTF.structPath_inv`; no escape above `P`, the field type being structural there,
    `hτ`), so replacing the node at `P` by a node typed at the field type's node `τQ` at `N`'s BC
    index re-checks the field. Round m3: when no mutable borrow crossed by `P` is related to the
    field type only by Subtype-MutableBorrow-Dead-Right (`hndr`); in that case the re-check is
    FALSE in general (#16 of `reports/bc3-inv-deadright.md`: the crossing need not stay
    forgettable), and the callers rewrite the crossing into a dead borrow instead (DEAD-RIGHT-F,
    `Env.FoldDeadRightStep.of_deadRightAlong`). -/
theorem Env.foldField_rebuild_struct {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {N u : Value}
    {τQ : BC.Ty} (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P N)
    (hτ : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P) τQ)
    (hu : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
        (PathElems.toBCS P)) u.toBC τQ)
    (hndr : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)) :
    ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (f' : Value),
        Write vs[k] P u f' →
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
  intro T_d' hT' hk'' f' hwP
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  cases hT.unique hT'
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
  have hsubBC : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      vs[k].toBC (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := hty trivial k hk hk''
  have hτk := hτ T_d' hT' hk''
  rcases BC.SubtypeTF.structPath_inv (Read.structAt_toBC hrN hP) hfwf
      (hsubBC.toTransFree hD hfwf) with
    ⟨τu, hstu, -, hrepc⟩ | ⟨Q₁, e, Q₂, τ₂, hQe, hst₁, hn⟩ | hdr
  · cases hstu.det hτk
    exact (hrepc _ _ (Write.toBC_replaceAt_struct P hP hrN hwP) hu).toSubtype
  · rw [hQe] at hτk
    exact absurd (hτk.prefix_structHead hst₁) hn
  · exact absurd hdr (hndr T_d' hT' hk'')

/-- Proof-only: **a rewrite of a node of a folded field** (round 43): in the named binding `i` of
    the current frame, inside the field `k` of the folded value `K` read at the folded spine `Q`,
    the node `N` at the loan spine `P` of the field is replaced by `u`, with `N ≤ u` at `N`'s index
    (for every loan set), `u` well formed and valid there, and the new field re-checked against
    `K`'s field type. The common shape of `Env.FoldResFlipStep` and `Env.FoldArlWrapStep`
    (`reports/bc3-design-f6b.md` §9.1 D3(b, c)), which fix `N` and `u`. Round m269A
    (`reports/bc3-wC-m261.md`, correction 1): the new node keeps `act_realized` of the old one
    (`N.ActRealized0_m257I → u.ActRealized0_m257I`): the LLBCα subtyping `N ≤ u` alone admits a
    `u` whose activated node no longer keeps the kills of its child (a raise of its stored type),
    and the step would then break `act_realized`. -/
def Env.FoldFieldRewrite (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (N u : Value)
    (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems) (f' : Value),
    i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P N ∧ Write vs[k] P u f' ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ N u) ∧
    u.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    u.AllValidLifetimes (Env.hctx Γ Ω) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    (N.ActRealized0_m257I → u.ActRealized0_m257I) ∧
    Ω' = Ω.update i out

/-- **A rewrite of a node of a folded field is a `Reorg-Subtype`** keeping the structural
    invariants and `toBC` (`Env.foldFieldRewrite_reorg`), when `u`'s borrows are `N`'s and its
    fold anchors are `N`'s. -/
theorem Env.FoldFieldRewrite.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N u : Value} {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω')
    (hxr : ∀ {R : PathElems} {y : Value}, Read u R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y)
    (hanc : ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa)) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, hQ, hrK, hwK,
    hP, hrN, hwP, hleaf, hxwf, hxal, hre, -, rfl⟩ := h
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  exact Env.foldFieldRewrite_reorg hwf hhw hacyc hcc hk hget hQ hrK hwK
    (Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ) hP hrN hwP hleaf hxwf hxal
    hxr (fun _ => hanc) hre

/-- **P3D across a rewrite of a node of a folded field**: the step only updates a binding of the
    current frame, so the outer frames, the hidden lifetimes and the anchors are kept. -/
theorem Env.FoldFieldRewrite.p3D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N u : Value} {Ω Ω' : Env} (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    {L Φ : Nat → Finset Lifetime} (hP3 : Env.P3D D L Φ Ω) : Env.P3D D L Φ Ω' := by
  obtain ⟨i, -, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -, -, -, -, -, -, -, -, -,
    -, -, -, rfl⟩ := h
  exact hP3.of_outFrames_eq (Env.outFrames_update_of_lt Ω i out hcur)
    (Env.ChainSubTuD.of_perm (fun a => by rw [hhid]) fun q => by rw [hanc])

end BorrowCheck.LLBCA

end
