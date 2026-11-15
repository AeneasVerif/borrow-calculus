module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldDesc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldHval
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrapArl

/-!
# #15 (F)-(iii): the dead image of a pass subject, from the hiding Fold's `endable` (round 33)

`reports/bc3-inv-fold15.md` §2.5 (iii), `reports/bc3-atk-fold15.md` §2 (claims 7, 8). When the
field descent of a BC-visible folded value `K` in the current frame reaches the pass subject
`M`'s image, a mutable-borrow type `&b mut (τ'_p | τ'_c)` (or the reserved-borrow type above it)
whose region `b` is dead in `Γ^Ω`, `M` has its full form in `Γ^Ω`: the hiding Fold's `hend`
(BC `endable(Γ, Ω)`) reaches `K`'s BC type along the visible path, its dead clause
`τ'_c ≤ τ'_p` holds there (`Env.arlPath_deadClause`, through the field type of `K`'s
constructor), and closes the tie (`HasType.full_of_deadClause`). The pass's NORM then applies
(`fold_pass_residual`'s `hfullB` branch).

Claim 8 (`hend` is in the pre-Fold `Γ`): `hideBase Γ γ⃗` has `Γ`'s live set
(`HideCtx.base_live`), so a region dead in `Γ^Ω` is dead in `hideBase Γ γ⃗`, where `hend` holds
(`BC.Ty.Endable.of_ctxLe`). Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The BC view of a folded value: its header's ADT type. -/
theorem Value.toBC_adt_folded_fwv (T : String) (n : Nat) (αs : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool) :
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC =
      .adt T (αs.map BC.LftVar.ofOpt) τs := by
  simp only [Value.toBC]
  congr 1
  induction αs with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, ← ih]
      simp

/-- Claim 8: a region dead in `Γ^Ω` over `hideBase Γ γ⃗` is dead in `hideBase Γ γ⃗` (whose live
    set is `Γ`'s: the hidden lifetimes are the only addition of `Γ^Ω`). -/
theorem Env.lftDead_hideBase_of_hctx_fwv {Γ₀ : BC.LftCtx} {Ω : Env} {b : Option Lifetime}
    (hb : BC.LftDead (Env.hctx Γ₀ Ω) b) : BC.LftDead Γ₀ b := by
  cases b with
  | none => exact (.emptyDead rfl)
  | some b₀ =>
      cases hb with
      | emptyDead hα_eq => cases hα_eq
      | dead hα_eq hn =>
          cases hα_eq
          exact .dead rfl fun hl => hn ((Env.hctx_live_mem_iff Γ₀ Ω b₀).mpr (.inl hl))

/-- **The full form of a pass subject at a dead image of a BC-visible folded value's field type**
    (`reports/bc3-inv-fold15.md` §2.5 (iii); the fold-pass twin of w3's
    `Env.arlFull_of_tie_endable_arlPath`): see the module docstring. `K` has no existential (its
    field types are those of `Subtype-Cons-Adt`'s instantiation); the index of `M`'s tie below
    `M`'s view is dead (`hfilt`). -/
theorem Env.foldFull_of_tie_endable_fwv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω) (hhw : Env.HiddenWf (hideBase Γ γs) Ω)
    (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC) {i : Nat} {x : String} {root : Value}
    {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {φ : Bool} {T_d : BC.TypeDecl} {k : Nat}
    {F img : BC.Ty} {Pτ : BC.PathElems} {b : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    {a : Lifetime} {τ_p : BC.Ty} {w : Value} {Α' : BC.LftSet}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hvis : root.VisibleAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs [] none φ))
    (hT : D.HasTypeDecl T T_d) (hF : (T_d.fieldTypes n αs τs)[k]? = some F)
    (hp : BC.Ty.ArlPathAt D F Pτ img) (himg : Env.ArlMBImg img b τ'_p τ'_c)
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α'
      (.mutBorrow (some a) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c))
    (hfilt : ∀ γ ∈ BC.LftSet.filterLe (Env.hctx (hideBase Γ γs) Ω) (some a) Α',
      BC.LftDead (Env.hctx (hideBase Γ γs) Ω) γ)
    (hb : BC.LftDead (Env.hctx (hideBase Γ γs) Ω) b) :
    HasType D Δ (Env.hctx (hideBase Γ γs) Ω) ∅ w τ_p ∨
      (BC.Forgettable D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' false
          (.mutBorrow (some a) τ_p w.toBC) ∧
        BC.Compat D (.mutBorrow (some a) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c)) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hmemCur : (BC.Binder.named x, root) ∈ Ω.curFrame.bindings :=
    List.mem_of_getElem? (by rw [Env.curFrame_bindings_getElem? hcur]; exact hget)
  -- `endable` in `hideBase Γ γ⃗`, at the root, then at `K` along the visible path
  have hall₀ : BC.Env.Endable D Δ.toBC (hideBase Γ γs) Ω.toBC := fun q hq hmq =>
    BC.Ty.Endable.of_ctxLe hh.ctxLe_base hh.ctxLe_of_base (hend q hq hmq)
  have hEroot : root.toBC.Endable D Δ.toBC (hideBase Γ γs) :=
    hall₀ _ _ (Env.mem_toBC_of_mem_curFrame hmemCur)
  have hEK := hrK.endable_visible hvis hEroot
  -- `K`'s well-formedness: BC view and no existential
  have hQs : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.of_visibleAlong hvis)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  have hKwf := (hwfK.weak hD).toBCWF
  obtain ⟨T_d', hT', -, -, -, -, -, hex, -⟩ := hwfK
  cases hT.unique hT'
  have hex' : T_d.ctorExists n = [] := by
    have h := (hex rfl).1
    simp only [List.length_nil] at h
    exact List.eq_nil_of_length_eq_zero h.symm
  rw [Value.toBC_adt_folded_fwv] at hEK hKwf
  have hpK : BC.Ty.ArlPathAt D (.adt T (αs.map BC.LftVar.ofOpt) τs) (.field k :: Pτ) img :=
    .consAdt hT hex' hF hp
  -- the dead clause in `hideBase Γ γ⃗`, moved to `Γ^Ω` (the image names no hidden lifetime)
  have hcp := Env.arlPath_deadClause hD (Env.lftDead_hideBase_of_hctx_fwv hb) hpK himg
    hKwf hEK
  have hiwf : img.WellFormed D Δ.toBC :=
    hpK.wellFormed hD hKwf
  have hX : ∀ z ∈ Ω.hidden, z ∉ img.lifetimes := by
    intro z hz hzl
    have hzK : z ∈ (Value.adt T n false (some (αs, θ₀)) τs vs [] none φ).toBC.lifetimes := by
      rw [Value.toBC_adt_folded_fwv]
      exact hpK.lifetimes_subset hzl
    have hm : z ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz, Read.toBC_lifetimes_subset hrK hvis hzK⟩
    rw [hhw.2.2.1 x root hmem] at hm
    exact Finset.notMem_empty z hm
  obtain ⟨hpw, hcw, hpl, hcl⟩ := himg.parts_arlPath hiwf
  have hcp' := BC.Subtype.hctx_of_not_mem (Ω := Ω) hD (fun z hz hzc => hX z hz (hcl hzc))
    (fun z hz hzp => hX z hz (hpl hzp)) hcw.toL (hcw.closed _) (hpw.closed _) hcp
  exact HasType.full_of_deadClause hsub hfilt hcp'

end BorrowCheck.LLBCA

end
