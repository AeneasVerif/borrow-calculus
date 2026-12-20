module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DeadGoodPath256
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass
public import BorrowCheck.LLBCA.Proofs.Typing.BotRegionPin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlDeadRegion
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Initialize
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadFormsHeader
public import BorrowCheck.LLBCA.Proofs.WfCtxP2
public import BorrowCheck.BC.Proofs.EndableEnd
public import BorrowCheck.BC.Proofs.StructPathInv
public import BorrowCheck.BC.Proofs.BotPremises

/-!
# DEAD-GOOD at the walk states of an End, and the dead-node case of the walk's dispatch (round m409B)

`reports/bc3-wI-m403.md` (DEAD-GOOD, plan DG-port / DG-thread / DG-dispatch), `reports/bc3-wI-m405.md`
(DEAD-GOOD at the call-return End), `reports/bc3-wB-m409.md`. LLBCα-side file (no BC file is edited).

* **DG-port**: m403I's four kernel-checked scratch lemmas (`Tests/M403IDeadGoodScratch.lean`, w4):
  `M403I.deadGood_post_m403I` (DG-1), `M403I.deadGood_hctx_m403I` (DG-2), `M403I.deadCongr_m403I`
  (DG-3), `M403I.trig_goodDead_forg_m403I` (DG-4).
* **DG-thread**: `Env.DeadGoodW_m403I` — the End's BC image `Ω'_r` is endable in `end(Γ, Α)` at the
  roots whose entry bindings are LLBCα-endable in `kill(Γ, Α)` (`Env.EntryEndableRoot_m409B`), read at a
  walk state (whose BC image is `Ω'_r`): `Env.ExitEndable` with that root set. Produced at every End by
  B8 (`Call.reorganization_endLifetimes_caller_framed_of`, at both entries) from
  `Env.ExitEndable.of_endableEntryRoots` (`Run.lean`, downstream of this file); at the REGULAR End every root qualifies
  (`Env.entryEndableRoot_regular_m409B`, from BC's `endable`), at the call-return End the endable entry
  roots only (m405I F4: no node-level DEAD-GOOD is available at the other roots). At a qualifying root
  the dead clauses along every transparent path hold (`Env.DeadGoodW_m403I.root_m409B`, through the tree's
  `BC.Ty.Endable.deadGood_m256A`), and go down to the field instances of every fold on a folded spine
  (`Value.foldFieldDeadGood_m409B`, through (GD) `BC.Ty.DeadGood_m256A.down` — nested headers included).
* **DG-dispatch** (BC half): `Value.deadNode_R_or_DR_m409B` — a trigger whose node in its fold field's
  declared type is a GOOD dead mutable-borrow type, reached structurally at the empty index, passes (R)
  or is crossed only by Dead-Right (at its own node or above): the tied Dead-Right class the dispatch
  takes first. The case predicate is `Env.TrigDeadNode_m409B`; the contradiction with the dispatch's
  negated tests is `Env.trigDeadNode_false_m409B` (`Cleanup/PostWalkKit.lean`, next to
  `Env.FoldDeadRightSomewhereT_m239B`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck BorrowCheck.BC

/-! ### DG-port: m403I's scratch lemmas -/

namespace M403I

/-- (DG-1, m403I; ported through the tree's round-m256A machinery) **The dead clause of a dead node
    in a field instance of a folded header of the post-End BC env.** `hall`: BC Reorg-EndLifetimes'
    premise (`endable(kill(Γ, Α), Ω)`), `hend`: its rewriting `Ω ↦ Ω_r`; `(x, T<αs, τs>) ∈ Ω_r`. The
    node is read along a transparent path (`BC.Ty.GPath_m256A`, which contains m403I's `Ty.ForgetAt`
    paths' structural steps and loan contents) of the field instance at non-dead existentials. m403I's
    scratch composed `BC.Endable.endLifetimes` with `BC.Ty.Endable.adt_fieldHeaderF_m254A`
    (`EndableDescent254.lean`, downstream of the walk's dispatch); here the composition is with
    `BC.Ty.Endable.deadGood_m256A` (an endable type is dead-good along these paths). -/
theorem deadGood_post_m403I {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γk : BC.LftCtx}
    (hD : D.WellFormed) {Ω Ω_r : BC.Env}
    (hall : BC.Env.Endable D Δ Γk Ω) (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ)
    (hend : BC.Env.EndLifetimes D Γk Ω Ω_r)
    {x : String} {T : String} {T_d : BC.TypeDecl} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hx : (x, BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs) ∈ Ω_r.bindings)
    (hwf : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ)
    {n : Nat} {γs : List (Option Lifetime)} {k : Nat} {τf : BC.Ty} {Pf : BC.PathElems}
    {β : Option Lifetime} {P C : BC.Ty}
    (hγ : ∀ g ∈ γs, ¬ BC.LftDead Γk g)
    (hd : D.HasTypeDecl T T_d) (hγl : γs.length = (T_d.ctorExists n).length)
    (hτf : (T_d.fieldTypesExists n αs τs γs)[k]? = some τf)
    (hS : BC.Ty.GPath_m256A D (fun g => ¬ BC.LftDead Γk g) τf Pf
      (.mutBorrow (BC.LftVar.ofOpt β) P C))
    (hβ : BC.LftDead Γk β) :
    BC.Subtype D Δ Γk ∅ C P := by
  have hall' := BC.Endable.endLifetimes hD hall hw hend
  exact (BC.Ty.Endable.deadGood_m256A hD (hall' _ _ hx) hwf).apply (.adt hd hγl hγ hτf hS) hβ

/-- (DG-2, m403I) the dead clause transferred to `Γ^Ω`. -/
theorem deadGood_hctx_m403I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {P C : BC.Ty} (hD : D.WellFormed)
    (hC : ∀ x ∈ Ω.hidden, x ∉ C.lifetimes) (hP : ∀ x ∈ Ω.hidden, x ∉ P.lifetimes)
    (hwC : C.WellFormedL D Δ.toBC) (hcC : C.Closed) (hcP : P.Closed)
    (h : BC.Subtype D Δ.toBC Γ ∅ C P) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ C P :=
  BC.Subtype.hctx_hidden hD hC hP hwC hcC hcP h

/-- (DG-3, m403I) **a view typed at a GOOD `∅`-node passes (R) or is forgettable.** -/
theorem deadCongr_m403I {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {G : BC.LftCtx}
    {α β : Option Lifetime} {τ_p wB P C : BC.Ty}
    (h : BC.SubtypeTF D Δ G ∅ (.mutBorrow α τ_p wB) (.mutBorrow β P C))
    (hgood : BC.Subtype D Δ G ∅ C P) :
    BC.Subtype D Δ G ∅ wB τ_p ∨ BC.Forgettable D Δ G ∅ false (.mutBorrow α τ_p wB) := by
  rcases SubtypeTF.mutBorrow_inv' h with ⟨-, hc, hp⟩ | ⟨-, hf, -⟩
  · left
    have he : BC.LftSet.filterLe G α ∅ = ∅ := by
      cases α with
      | none => rfl
      | some a => simp [BC.LftSet.filterLe]
    rw [he] at hc
    exact BC.Subtype.trans (BC.Subtype.trans hc hgood) hp
  · exact .inr hf

/-- (DG-4, m403I) **a trigger at a good `∅`-node is in the forgettable (tied Dead-Right) branch**:
    with `M = MB(ℓ, α₀, some a, τ_p_0, τ_p, w)` (BC view `&a mut (τ_p | w.toBC)`) failing (R) in
    `G` (`hnt`), its trans-free typing at `&∅ mut (P | C)` with `C ≤ P` in `G` is a
    Subtype-MutableBorrow-Dead-Right: the view is forgettable. -/
theorem trig_goodDead_forg_m403I {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {a β : Option Lifetime} {τ_p P C : BC.Ty} {w : Value}
    (h : BC.SubtypeTF D Δ.toBC G ∅ (.mutBorrow a τ_p w.toBC) (.mutBorrow β P C))
    (hgood : BC.Subtype D Δ.toBC G ∅ C P)
    (hnt : ¬ HasType D Δ G ∅ w τ_p) :
    BC.Forgettable D Δ.toBC G ∅ false (.mutBorrow a τ_p w.toBC) := by
  rcases deadCongr_m403I h hgood with hR | hf
  · exact absurd hR hnt
  · exact hf

end M403I

/-! ### DG-thread: DEAD-GOOD at the walk states -/

/-- Proof-only (round m409B): **`x` is an endable entry root of the End**: every current-frame binding
    named `x` at the End's entry `Ω₀` is LLBCα-endable in `kill(Γ, Α)`. At the regular End every name
    is one (`Env.entryEndableRoot_regular_m409B`); at the call-return End (relaxed
    `Env.EndableOrNoHard`) the roots that are not are the `NoHard` ones. -/
def Env.EntryEndableRoot_m409B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω₀ : Env) (x : String) : Prop :=
  ∀ v, (BC.Binder.named x, v) ∈ Ω₀.curFrame.bindings → v.Endable D Δ (Γ.kill Alpha)

/-- Proof-only (round m409B; m403I's `Env.DeadGoodW_m403I`, DG-thread): **DEAD-GOOD at a walk state
    `Ω₁` of the End `Ω₀ ⇝ end(Γ, Α)`**: the BC view of every current-frame binding of `Ω₁` named by an
    endable entry root is endable in `end(Γ, Α)` (`Env.ExitEndable` with that root set, unfolded:
    `ExitLive.lean` is downstream of the walk's dispatch). Its dead clauses along every
    transparent path — through the field instances of the folds at any depth — follow
    (`Env.DeadGoodW_m403I.root_m409B`, `Value.foldFieldDeadGood_m409B`). -/
def Env.DeadGoodW_m403I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω₀ Ω₁ : Env) : Prop :=
  ∀ x τ, (x, τ) ∈ Ω₁.toBC.bindings → Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x →
    τ.Endable D Δ.toBC (Γ.endLifetimes Alpha)

/-- **At the regular End every name is an endable entry root** (round m409B): BC's
    Reorg-EndLifetimes premise `endable(kill(Γ, Α), toBC Ω₀)` gives LLBCα endability of the entry
    (`Env.SimInvariant.endable_of_toBC`). So a premise `¬ Env.EntryEndableRoot_m409B … x` (row
    `candidateT_m206C`'s `hdn`) is false at every regular End: it can only hold at the call-return End
    (no BC `endable` premise, `Call.reorganization_endLifetimes_frameTransport_of`). -/
theorem Env.entryEndableRoot_regular_m409B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω₀)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hall : BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω₀.toBC) (x : String) :
    Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x := by
  have hE : Endable D Δ (Γ.kill Alpha) Ω₀ := Env.SimInvariant.endable_of_toBC
    (by simpa [Env.consAnonList] using hinv.core.wellFormedAndLive) hgroup hinv.varFrozen hall
  exact fun v hv => hE hv

/-- **The root's dead clauses** (round m409B): at a current-frame binding named by an endable entry
    root, the BC view is dead-good in `Γ^Ω` — endable in `Γ` (DEAD-GOOD), hence in `Γ^Ω` (it names
    no hidden lifetime, `BC.Ty.Endable.hctx_of_not_mem`), hence dead-good
    (`BC.Ty.Endable.deadGood_m256A`). -/
theorem Env.DeadGoodW_m403I.root_m409B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω : Env} (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω)
    (hwfL : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω)
    (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω) {p : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hlt : p < Ω.curFrame.bindings.length)
    (hE : Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x) :
    BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω) root.toBC := by
  have hD : D.WellFormed := hwfL.declsWf
  have hcurget : Ω.curFrame.bindings[p]? = some (.named x, root) := by
    have hget' := hget
    rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hlt] at hget'
    exact hget'
  have hendr : root.toBC.Endable D Δ.toBC (Γ.endLifetimes Alpha) := by
    apply hdg x root.toBC _ hE
    simp only [Env.toBC, bindingsToBC]
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hcurget, rfl⟩
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hw := ((hwfL.bindingsWf _ hmem).weak hD).toBCWF
  have hdisj := hhw.2.2.1 x root hmem
  have hX : ∀ y ∈ Ω.hidden, y ∉ root.toBC.lifetimes := by
    intro y hy hyl
    have hm : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, hyl⟩
    rw [hdisj] at hm
    simp at hm
  exact BC.Ty.Endable.deadGood_m256A hD (BC.Ty.Endable.hctx_of_not_mem hD hendr hX hw.toL hw.closed)
    hw

/-- A structural path of a BC type is a transparent path (round m409B). -/
theorem BC.Ty.StructAt.gpath_m409B {D : BC.DeclCtx} {ok : Option Lifetime → Prop} {τ u : BC.Ty}
    {P : BC.PathElems} (h : BC.Ty.StructAt τ P u) : BC.Ty.GPath_m256A D ok τ P u := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutBorrow _ ih => exact .mutBorrow ih

/-- A replacement at the empty path is the replacing type (round m409B). -/
theorem BC.Ty.ReplaceAt.nil_eq_m409B {σ u w σ' : BC.Ty} (h : BC.Ty.ReplaceAt σ [] u w σ') :
    σ' = w := by
  generalize hP : ([] : BC.PathElems) = P at h
  cases h with
  | nil => rfl
  | box => cases hP
  | tuple => cases hP
  | cons => cases hP
  | mutBorrow => cases hP

/-- `PathElems.toBCS` distributes over `++` (round m409B; copy of `PathElems.toBCS_append_m192B`,
    which is not upstream of the walk's dispatch). -/
theorem PathElems.toBCS_append_m409B :
    ∀ (P R : PathElems), PathElems.toBCS (P ++ R) = PathElems.toBCS P ++ PathElems.toBCS R
  | [], _ => rfl
  | e :: P, R => by
      cases e with
      | field i => simp only [List.cons_append, PathElems.toBCS, PathElems.toBCS_append_m409B P R]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp only [List.cons_append, PathElems.toBCS, PathElems.toBCS_append_m409B P R]

/-- **The dead clauses of a fold field's declared type** (round m409B): from a root whose BC view is
    dead-good (anchors hidden, hidden lifetimes live), the folded value read along a folded spine
    is dead-good (`Value.deadGood_pinAlong_m256A`: through the field instances of every fold
    crossed, by (GD)), and so is each of its field instances at its hidden (live) existentials. -/
theorem Value.foldFieldDeadGood_m409B {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Θ : BC.LftCtx} {root : Value} {Α : BC.LftSet} {ad : Bool} {Q : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {T_d : BC.TypeDecl} {k : Nat}
    {F : BC.Ty} (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwf : root.WellFormed D Δ Θ Α ad) (hah : root.AnchorsHidden) (hhl : root.HiddenLive Θ)
    (hg : BC.Ty.DeadGood_m256A D Δ.toBC Θ root.toBC) (hd : D.HasTypeDecl T T_d)
    (hF : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F) :
    BC.Ty.DeadGood_m256A D Δ.toBC Θ F := by
  have hgK := Value.deadGood_pinAlong_m256A hD (hQ.pinAlong Q) hrK hwf hah hhl hg
  have hwfK := Value.WellFormed.read_at_spine hrK hwf hQ
  obtain ⟨T_d', hd', -, -, -, -, -, hex, -⟩ := hwfK
  obtain rfl := hd.unique hd'
  obtain ⟨hηl, -, -⟩ := hex rfl
  have hok : ∀ g ∈ ηs.map some, ¬ BC.LftDead Θ g := by
    intro g hg' hdead
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hg'
    cases hdead with
    | dead heq hnl =>
        cases heq
        exact hnl (hhl η (hrK.hidden_subset η (by simp [Value.hidden, hη])))
    | emptyDead heq => cases heq
  simp only [Value.toBC] at hgK
  rw [coe_list_ofOpt_m256A] at hgK
  exact hgK.along (.adt hd (by simpa using hηl) hok hF .nil)

/-! ### DG-dispatch, the BC half -/

/-- **A trigger typed at a GOOD dead node passes (R) or is crossed by Dead-Right only** (round
    m409B; DG-3 at the trigger's own node, with the structural inversion
    `BC.SubtypeTF.structPath_inv` of the field's typing): `fv` (a fold field) is typed `fv ≤ F` at the
    empty index, `F` is dead-good, and the trigger `M = MB(ℓ, α₀, some a, τ_p_0, τ_p, w)` at the
    structural path `R` of `fv` sits where `F` reads the dead `&β mut (P | C)`. Then `C ≤ P`; if the
    congruence premises at `M` hold, `w ≤ C ≤ P ≤ τ_p` is (R); otherwise `M` is related to the node
    only by Dead-Right (`BC.SubtypeTF.OnlyDeadRight`), a Dead-Right crossing along `R ++ [deref]`;
    or the inversion meets a Dead-Right crossing strictly above `M` (a node judgement above `M` is
    impossible: `F` is structural down to `R`). -/
theorem Value.deadNode_R_or_DR_m409B {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {F : BC.Ty} {fv : Value} {R : PathElems} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option Lifetime} {P C : BC.Ty}
    (hgF : BC.Ty.DeadGood_m256A D Δ.toBC G F)
    (hfw : fv.toBC.WellFormed D Δ.toBC)
    (hsub : BC.SubtypeTF D Δ.toBC G ∅ fv.toBC F)
    (hR : fv.StructAlong R) (hrM : Read fv R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hst : BC.Ty.StructAt F (PathElems.toBCS R) (.mutBorrow (BC.LftVar.ofOpt β) P C))
    (hβ : BC.LftDead G β) :
    HasType D Δ G ∅ w τ_p ∨
      BC.SubtypeTF.DeadRightAlong D Δ.toBC G ∅ fv.toBC F (PathElems.toBCS R ++ [.deref]) ∨
      BC.SubtypeTF.DeadRightAlong D Δ.toBC G ∅ fv.toBC F (PathElems.toBCS R) := by
  have hgood : BC.Subtype D Δ.toBC G ∅ C P :=
    hgF.apply (BC.Ty.StructAt.gpath_m409B hst) hβ
  have hσ : BC.Ty.StructAt fv.toBC (PathElems.toBCS R)
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC :=
    Read.structAt_toBC hrM hR
  rcases BC.SubtypeTF.structPath_inv hσ hfw hsub with
    ⟨τu, hstu, -, -⟩ | ⟨Q₁, e, Q₂, τ₂, hQe, hst₂, hnh⟩ | hdr
  · by_cases hcong : BC.LftGe G (some a) β ∧ BC.SubtypeTF D Δ.toBC G ∅ P τ_p ∧
        BC.SubtypeTF D Δ.toBC G (BC.LftSet.filterLe G (some a) ∅) w.toBC C ∧
        P.WellFormed D Δ.toBC
    · left
      obtain ⟨-, hp, hc, -⟩ := hcong
      rw [BC.LftSet.filterLe_empty] at hc
      exact BC.Subtype.trans (BC.Subtype.trans hc.toSubtype hgood) hp.toSubtype
    · right
      left
      refine ⟨PathElems.toBCS R, [], some a, β, τ_p, w.toBC, P, C, rfl,
        by simpa only [Value.toBC] using hσ, by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hst, ?_⟩
      rw [BC.Ty.alphaS_empty]
      exact ⟨hβ, hcong⟩
  · rw [hQe] at hst
    exact absurd (hst.prefix_structHead hst₂) hnh
  · exact .inr (.inr hdr)

/-- **`Value.deadNode_R_or_DR_m409B` at any index** (round m497B, P5a / CT-5): the field typed at
    the index `Α` (the fold's LLBCα index), the trigger's content compared at `∅` (`hflt`); the
    Dead-Right crossings are tracked at `Α`. -/
theorem Value.deadNode_R_or_DRA_m497B {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {Α : BC.LftSet} {F : BC.Ty} {fv : Value} {R : PathElems} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option Lifetime} {P C : BC.Ty}
    (hgF : BC.Ty.DeadGood_m256A D Δ.toBC G F)
    (hfw : fv.toBC.WellFormed D Δ.toBC)
    (hsub : BC.SubtypeTF D Δ.toBC G Α fv.toBC F)
    (hflt : BC.LftSet.filterLe G (some a) (BC.Ty.alphaS G Α fv.toBC (PathElems.toBCS R)) = ∅)
    (hR : fv.StructAlong R) (hrM : Read fv R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hst : BC.Ty.StructAt F (PathElems.toBCS R) (.mutBorrow (BC.LftVar.ofOpt β) P C))
    (hβ : BC.LftDead G β) :
    HasType D Δ G ∅ w τ_p ∨
      BC.SubtypeTF.DeadRightAlong D Δ.toBC G Α fv.toBC F (PathElems.toBCS R ++ [.deref]) ∨
      BC.SubtypeTF.DeadRightAlong D Δ.toBC G Α fv.toBC F (PathElems.toBCS R) := by
  have hgood : BC.Subtype D Δ.toBC G ∅ C P :=
    hgF.apply (BC.Ty.StructAt.gpath_m409B hst) hβ
  have hσ : BC.Ty.StructAt fv.toBC (PathElems.toBCS R)
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC :=
    Read.structAt_toBC hrM hR
  rcases BC.SubtypeTF.structPath_inv hσ hfw hsub with
    ⟨τu, hstu, -, -⟩ | ⟨Q₁, e, Q₂, τ₂, hQe, hst₂, hnh⟩ | hdr
  · by_cases hcong : BC.LftGe G (some a) β ∧ BC.SubtypeTF D Δ.toBC G ∅ P τ_p ∧
        BC.SubtypeTF D Δ.toBC G
          (BC.LftSet.filterLe G (some a) (BC.Ty.alphaS G Α fv.toBC (PathElems.toBCS R)))
          w.toBC C ∧
        P.WellFormed D Δ.toBC
    · left
      obtain ⟨-, hp, hc, -⟩ := hcong
      rw [hflt] at hc
      exact BC.Subtype.trans (BC.Subtype.trans hc.toSubtype hgood) hp.toSubtype
    · right
      left
      exact ⟨PathElems.toBCS R, [], some a, β, τ_p, w.toBC, P, C, rfl,
        by simpa only [Value.toBC] using hσ, by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hst,
        ⟨hβ, hcong⟩⟩
  · rw [hQe] at hst
    exact absurd (hst.prefix_structHead hst₂) hnh
  · exact .inr (.inr hdr)

/-- Proof-only (round m409B): **the dead-node case of a walk trigger** at the path `W` of `root`:
    `W` enters a field `k` of a fold (of any depth: `Q` is a folded spine) and reaches the trigger
    from the field by a structural path `R`; the field's declared type reads, at `R`, a mutable-borrow
    type with a DEAD region (`G`), and the fold field is typed at the empty index (no visible shared
    loan above it). The KNF shape (`reports/bc3-wB-m396.md` cp. 3) is in this class. Under DEAD-GOOD
    at the root (`Env.DeadGoodW_m403I` with an endable entry root) the dispatch refutes it with the
    walk's other tests (`Env.trigDeadNode_false_m409B`); row `candidateT_m206C` takes the rest
    (`hdn`). Round m497B (P5a, CT-5 of `reports/bc3-wI-m495.md`): the field's LLBCα index need not be
    empty, only free of the hidden lifetimes `hid` (then the trigger's content is still compared at
    `∅`, `BC.LftSet.filterLe_sel_m495I`, and `Value.deadNode_R_or_DRA_m497B` runs at the index). -/
def Env.TrigDeadNode_m409B (D : BC.DeclCtx) (G : BC.LftCtx) (Ω : Env) (root : Value)
    (W : PathElems) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (_ : k < vs.length) (R : PathElems) (T_d : BC.TypeDecl) (F : BC.Ty) (β : Option Lifetime)
    (P C : BC.Ty),
    W = Q ++ .field k :: R ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ D.HasTypeDecl T T_d ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F ∧
    (∀ η, some η ∈ Value.alphaAt G ∅ root Q →
      η ∉ Ω.hidden ∧ ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe G (some c.longer) (some η)) ∧
    vs[k].StructAlong R ∧
    BC.Ty.StructAt F (PathElems.toBCS R) (.mutBorrow (BC.LftVar.ofOpt β) P C) ∧ BC.LftDead G β

/-- Proof-only (round m409B): **the forgotten-above case of a walk trigger** at the path `W` of
    `root`: `W` enters a field `k` of a fold on a folded spine `Q` and reaches the trigger from the
    field by a structural path `R₀ ++ R'`; the field's declared type reads `⊥(τ_b)` at `R₀` (at the
    trigger itself when `R' = []`), and the field is typed at the empty index. The dispatch takes a
    DEAD-RIGHT-F there (`Env.progress_trigBotAbove_m409B`: Subtype-Bot's premises at the stop, the
    first mutable borrow below it rewritten into a dead borrow, ESC-WRAP's
    `Env.progress_forgStop_m404B`); row `candidateT_m206C` takes its negation (`hnB`). Round m497B
    (P5a, CT-5): the field is typed at ANY index (was: the empty one; ESC-WRAP's step takes the
    stop's own index, so no index conjunct is needed). -/
def Env.TrigBotAbove_m409B (D : BC.DeclCtx) (root : Value) (W : PathElems) :
    Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (_ : k < vs.length) (R₀ R' : PathElems) (T_d : BC.TypeDecl) (F τ_b : BC.Ty),
    W = Q ++ .field k :: (R₀ ++ R') ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ D.HasTypeDecl T T_d ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F ∧ vs[k].StructAlong (R₀ ++ R') ∧
    BC.Ty.StructAt F (PathElems.toBCS R₀) (.bot τ_b)

/-- A structural path crosses no loan (round m409B). -/
theorem Value.StructAlong.not_loan_m409B {v u : Value} {R₁ R₂ : PathElems}
    (hs : v.StructAlong (R₁ ++ .loan :: R₂)) (hr : Read v R₁ u) : False := by
  have h := (Value.StructAlong.split_fw hs hr).2
  cases u with
  | _ => simp [Value.StructAlong] at h

end BorrowCheck.LLBCA

end
