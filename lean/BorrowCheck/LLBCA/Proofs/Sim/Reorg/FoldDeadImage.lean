module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldDesc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldHval
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrapArl
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassNormLoan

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


/-- **DEAD-RIGHT-F along the field descent** (round m186B; slice `drTie` of
    `fold_pass_residual_open_m172A`, `reports/m142D-part-B.md` §6 P3): the pass's borrow
    `M = MB(ℓ, α₀, some a, …)` at the loan path `Q` of the field `k` of a folded value
    (`Value.SLPathFP`), whose field typing's descent along `Q'` (`BC.SubtypeTF.fieldDesc_fwv`, any
    congruences, Subtype-Cons-Adt, source peels and target peels) reaches `M` below a target node
    `&β mut (τ'_p | τ'_c)` (`BC.SubtypeTF.DescTgt_m186B`: well formed and valid as the field type is)
    with `β` dead and `M` forgettable and compatible with it (Subtype-MutableBorrow-Dead-Right's
    premises). `M` is rewritten into `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some M)`: the leaf is LLBCα
    Subtype-MutableBorrow-Dead-Right (`M`'s forgettability is index-free) and the field re-checks
    by the descent's rebuild with the reflexive leaf. `Env.FoldDeadRightAt.of_loanLeaf` is the
    special case of a congruent descent. -/
theorem Env.FoldDeadRightAt.of_descLeaf_m186B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {Α' : BC.LftSet} {β : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (htg : BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
      (.mutBorrow β τ'_p τ'_c))
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP vs[k].toBC Q'
        (.mutBorrow (some a : Option Lifetime) τ_p w.toBC) w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.mutBorrow β τ'_p τ'_c) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false
      (.mutBorrow (some a : Option Lifetime) τ_p w.toBC))
    (hcomp : BC.Compat D (.mutBorrow (some a : Option Lifetime) τ_p w.toBC)
      (.mutBorrow β τ'_p τ'_c)) :
    ∃ out, Env.FoldDeadRightAt D Δ Γ i Ω (Ω.update i out) ∧ ∃ nv, Write root Q₀ nv out := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, hvs, hτwf⟩ := hwfK₀
  cases hT.unique hT'
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  have hτkwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have hσQ := hsQ.read_toBC hrM
  have hCto : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC =
      .mutBorrow (some a : Option Lifetime) τ_p w.toBC := by
    rw [Value.toBC]
  rw [hCto] at hσQ
  have hwN := hσQ.wellFormed hfwf
  -- the node's forgettability is index-free
  obtain ⟨hkf, hcf⟩ := BC.Forgettable.mutBorrow_inv hD hwN hfB
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: Q) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine Q hsQ.loanSpine⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrM⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hfB' : BC.Forgettable D Δ.toBC Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] Q)
      false (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC := by
    rw [hCto]
    exact .mutBorrow rfl hkf hcf.change_alpha_inside
  have hrAll : Read root (Q₀ ++ .field k :: Q) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrM)
  have hEN : EnvRead Ω ⟨i, Q₀ ++ .field k :: Q⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
    .base hl hrAll
  have halN : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q₀ ++ .field k :: Q := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ₀.var_bot_not_mem.2,
      (Value.LoanSpineAlong.foldedSpine Q hsQ.loanSpine).var_bot_not_mem.2⟩
  have hancN : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).AnchorsDead Γh :=
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB' hHLN hancN
  -- the target node: a node of the field type (well formed, valid)
  have hwτ₁ := htg.1 hD hτkwf
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwτ₁
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨hαs, hτsv, -, -, -⟩ := halK
  have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q₀⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
    (List.getElem_mem hk')
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp (htg.2 _ hτf)
  have hcompT : CompatType D (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) (.mutBorrow β τ'_p τ'_c) := by
    unfold CompatType
    rw [hCto]
    exact hcomp
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] Q) := by
    unfold Value.WellFormed
    exact ⟨hpc, hβ, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrM (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
    (some (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := hsQ.write_toBC hrM hwP
  rw [hCto] at hrep
  have hre : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q₀) f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' hk''
    cases hT.unique hT'
    exact (hreb _ _ hrep (.refl (by simp [Value.toBC]))).toSubtype
  have hhard : ∀ P' S y, Q = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅ := by
    intro P' S y hPS hy
    by_cases hS : S = []
    · subst hS
      rw [List.append_nil] at hPS
      subst hPS
      cases Read.det hy hrM
      rfl
    · exact hsQ.hardInit_strict P' S hPS hS hy
  exact ⟨out, ⟨x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q, f', ℓ, α₀, some a, τ_p_0,
    τ_p, w, β, τ'_p, τ'_c, hget, hQ₀, hrK, hwK, hsQ.loanSpine, hrM, hwP, hhard,
    fun _ => .mutBorrowDeadRight rfl hβ (.refl rfl) hforg hpc hcompT, hxwf,
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩, hre, rfl⟩, _, hwK⟩

end BorrowCheck.LLBCA

end
