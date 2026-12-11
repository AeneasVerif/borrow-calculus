module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DrRun571
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ResWrap518
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldDesc

/-!
# DR-RUN with FOLD and RESERVATION levels: the BC layer, the paths, the generalised chain (round m587B)

`reports/bc3-wB-m587.md`; design `reports/bc3-wI-m585.md` (investigator m585I, kernel-checked mini
layer `w4/.../Tests/M585IDrXScratch.lean`).

DR-RUN (`Env.DrChain_m571A`, m571A / m578A) re-chooses a run of STALE activated nodes at the violator
`M`'s image only, replacing every level's stale image of `M` by the container's DEAD mutable-borrow
image `t_M = &r mut (PM | CM)`. This file generalises the chain:
* **RESERVATION levels** are path steps: a live reserved loan `RL(true)` crossed between two levels is
  entered at its CURRENT, X-path element `.deref` on a `resLoan` head (`resCurL`, added to the three
  relations of `DrRun571.lean`, round m587B); the LLBCα paths are `Value.SLPathRX_m585`
  (`Value.SLPathFP` plus `RL(true)`'s content);
* **FOLD levels**: an unanchored fold `K = T<αs, τs>{…}` whose header argument `j` (covariant,
  non-call) holds `K`'s own stale image `uK` of `M` at the path `Pa`. DR-NEST at the level above
  replaces its image of `K`'s header at that argument (a FOLD HOP of the location: `BC.Ty.AtL_m585`,
  `BC.Ty.ReplL_m585`, `BC.CongrL_m585` — the X relations followed by at most one Subtype-Adt step into
  argument `j`, kept OUT of the three inductives, whose `subAny` / `replace2` / `refl` would otherwise
  need covariance and well-formedness premises); RELAX-DEAD of `K` is then a header re-choice at
  argument `j` (`uK ↦ t_M`, Subtype-Adt at every index, `BC.SubtypeTF.adtArgStep_m585`); below `K`
  the chain continues in `K`'s field with a SEMANTIC field acceptance (`foldNode`) or ends with
  DEAD-RIGHT-F of `M` (`foldLeaf`).

The chain `Env.DrChainG_m585` carries the dead image `t_M` (its region `r` and payload) as a
parameter: every level's re-chosen node is fixed by it. The top data are `Env.DrRunDGA_m585`
(activated container) and `Env.DrRunDGF_m585` (fold-field container); the pass producers are in
`Reorg/FoldPassDrFold585.lean`.

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-! ### Extended paths: append, determinism, reads of a congruence -/

/-- A replacement inside the node replaced along an extended path. -/
theorem Ty.ReplX_m571A.append_m585 {σ n n' u w σ' : Ty} {P Q : PathElems}
    (h : Ty.ReplX_m571A σ P n n' σ') (h' : Ty.ReplX_m571A n Q u w n') :
    Ty.ReplX_m571A σ (P ++ Q) u w σ' := by
  induction h with
  | nil => exact h'
  | box _ ih => exact .box (ih h')
  | tuple hget _ ih => exact .tuple hget (ih h')
  | cons hget _ ih => exact .cons hget (ih h')
  | mutBorrow _ ih => exact .mutBorrow (ih h')
  | mutLoan _ ih => exact .mutLoan (ih h')
  | shrLoan _ ih => exact .shrLoan (ih h')
  | ite0 _ ih => exact .ite0 (ih h')
  | ite1 _ ih => exact .ite1 (ih h')
  | resCur _ ih => exact .resCur (ih h')
  | resFut _ ih => exact .resFut (ih h')
  | resCurL _ ih => exact .resCurL (ih h')
  | variants hl hget _ ih => exact .variants hl hget (ih h')

/-- An extended path reads at most one node. -/
theorem Ty.AtX_m571A.det_m585 {σ u : Ty} {P : PathElems} (h : Ty.AtX_m571A σ P u) :
    ∀ {u'}, Ty.AtX_m571A σ P u' → u = u' := by
  induction h with
  | nil => intro u' h'; cases h'; rfl
  | box _ ih => intro u' h'; cases h' with | box h' => exact ih h'
  | tuple hget _ ih =>
      intro u' h'
      cases h' with
      | tuple hget' h' =>
          rw [hget] at hget'
          cases hget'
          exact ih h'
  | cons hget _ ih =>
      intro u' h'
      cases h' with
      | cons hget' h' =>
          rw [hget] at hget'
          cases hget'
          exact ih h'
  | mutBorrow _ ih => intro u' h'; cases h' with | mutBorrow h' => exact ih h'
  | mutLoan _ ih => intro u' h'; cases h' with | mutLoan h' => exact ih h'
  | shrLoan _ ih => intro u' h'; cases h' with | shrLoan h' => exact ih h'
  | ite0 _ ih => intro u' h'; cases h' with | ite0 h' => exact ih h'
  | ite1 _ ih => intro u' h'; cases h' with | ite1 h' => exact ih h'
  | resCur _ ih => intro u' h'; cases h' with | resCur h' => exact ih h'
  | resFut _ ih => intro u' h'; cases h' with | resFut h' => exact ih h'
  | resCurL _ ih => intro u' h'; cases h' with | resCurL h' => exact ih h'
  | variants hl hget _ ih =>
      intro u' h'
      cases h' with
      | variants hl' hget' h' =>
          rw [hl] at hl'
          cases hl'
          rw [hget] at hget'
          cases hget'
          exact ih h'

/-- The target of an extended congruent decomposition reads its leaf. -/
theorem CongrX_m571A.readT_m585 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : LftSet}
    {σ τ u t : Ty} {P : PathElems} (h : CongrX_m571A D Δ Γ Α σ τ P u t Α') :
    Ty.AtX_m571A τ P t := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | mutBorrow _ _ _ _ ih => exact .mutBorrow ih
  | tuple _ hget' _ _ _ ih => exact .tuple hget' ih
  | cons _ hget' _ _ _ _ _ _ ih => exact .cons hget' ih
  | mutLoan _ _ ih => exact .mutLoan ih
  | shrLoan _ _ ih => exact .shrLoan ih
  | ite0 _ _ ih => exact .ite0 ih
  | ite1 _ _ ih => exact .ite1 ih
  | resCur _ _ _ _ _ ih => exact .resCur ih
  | resFut _ _ _ _ _ _ ih => exact .resFut ih
  | resCurL _ _ _ _ _ _ ih => exact .resCurL ih
  | variants _ _ _ hl' _ hk' _ _ ih => exact .variants hl' hk' ih

/-- The source of an extended congruent decomposition reads its leaf. -/
theorem CongrX_m571A.readS_m585 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : LftSet}
    {σ τ u t : Ty} {P : PathElems} (h : CongrX_m571A D Δ Γ Α σ τ P u t Α') :
    Ty.AtX_m571A σ P u := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | mutBorrow _ _ _ _ ih => exact .mutBorrow ih
  | tuple hget _ _ _ _ ih => exact .tuple hget ih
  | cons hget _ _ _ _ _ _ _ ih => exact .cons hget ih
  | mutLoan _ _ ih => exact .mutLoan ih
  | shrLoan _ _ ih => exact .shrLoan ih
  | ite0 _ _ ih => exact .ite0 ih
  | ite1 _ _ ih => exact .ite1 ih
  | resCur _ _ _ _ _ ih => exact .resCur ih
  | resFut _ _ _ _ _ _ ih => exact .resFut ih
  | resCurL _ _ _ _ _ _ ih => exact .resCurL ih
  | variants _ _ hl _ hk _ _ _ ih => exact .variants hl hk ih

/-! ### The fold hop -/

/-- Proof-only (round m587B): **a fold hop** of a location — none, or `(T, j, Pa)`: into the type
    argument `j` of the ADT `T` read at the location's path, then the path `Pa` inside it. -/
abbrev Hop_m585 := Option (String × Nat × PathElems)

/-- Proof-only (round m587B): **the covariance of a fold hop** — the argument entered is covariant and
    not a call parameter, for every declaration of the ADT. -/
def CovH_m585 (D : DeclCtx) : Hop_m585 → Prop
  | none => True
  | some (T, j, _) => ∀ T_d, D.HasTypeDecl T T_d →
      T_d.tyVarVariance j = .covariant ∧ T_d.varIsCall j = false

/-- Proof-only (round m587B): **a location of a type**: an extended path `P`, then at most one fold
    hop. -/
inductive Ty.AtL_m585 : Ty → PathElems → Hop_m585 → Ty → Prop
  | x {σ u : Ty} {P : PathElems} : Ty.AtX_m571A σ P u → Ty.AtL_m585 σ P none u
  | hop {σ u τ : Ty} {P Pa : PathElems} {T : String} {αs : List (Option LftVar)} {τs : List Ty}
      {j : Nat} :
      Ty.AtX_m571A σ P (.adt T αs τs) → τs[j]? = some τ → Ty.AtX_m571A τ Pa u →
      Ty.AtL_m585 σ P (some (T, j, Pa)) u

/-- Proof-only (round m587B): **a one-node replacement at a location** (`Ty.AtL_m585`). -/
inductive Ty.ReplL_m585 : Ty → PathElems → Hop_m585 → Ty → Ty → Ty → Prop
  | x {σ u w σ' : Ty} {P : PathElems} : Ty.ReplX_m571A σ P u w σ' → Ty.ReplL_m585 σ P none u w σ'
  | hop {σ u w σ' τ τ' : Ty} {P Pa : PathElems} {T : String} {αs : List (Option LftVar)}
      {τs : List Ty} {j : Nat} :
      τs[j]? = some τ → Ty.ReplX_m571A τ Pa u w τ' →
      Ty.ReplX_m571A σ P (.adt T αs τs) (.adt T αs (τs.set j τ')) σ' →
      Ty.ReplL_m585 σ P (some (T, j, Pa)) u w σ'

/-- Proof-only (round m587B): **a congruent decomposition down to a location** — the extended
    decomposition (`BC.CongrX_m571A`) to the location's path, then (fold hop) Subtype-Adt at a
    covariant, non-call argument `j`, decomposed at `∅` by an extended decomposition down to the leaf.
    The other premises of Subtype-Adt (lifetimes, the other arguments, the call clause, the
    arguments' well-formedness) are the siblings. -/
inductive CongrL_m585 (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    LftSet → Ty → Ty → PathElems → Hop_m585 → Ty → Ty → LftSet → Prop
  | x {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems} :
      CongrX_m571A D Δ Γ Α σ τ P u t Α' → CongrL_m585 D Δ Γ Α σ τ P none u t Α'
  | hop {Α Α' Α₁ : LftSet} {σ τ u t : Ty} {P Pa : PathElems} {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Ty} {j : Nat} {σj τj : Ty} :
      D.HasTypeDecl T T_d → τs[j]? = some σj → τs'[j]? = some τj →
      T_d.tyVarVariance j = .covariant → T_d.varIsCall j = false →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ k (hk : k < τs.length), SubtypeVTF D Δ Γ (T_d.tyVarVariance k) τs[k] τs'[k]) →
      (∀ k (hk : k < τs.length), T_d.varIsCall k = true →
        SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance k) τs[k] τs'[k]) →
      (∀ k (hk : k < τs'.length), Ty.WellFormed D Δ τs'[k]) →
      (∀ k (hk : k < τs.length), Ty.WellFormed D Δ τs[k]) →
      CongrX_m571A D Δ Γ Α σ τ P (.adt T (αs.map LftVar.ofOpt) τs)
        (.adt T (αs'.map LftVar.ofOpt) τs') Α₁ →
      CongrX_m571A D Δ Γ ∅ σj τj Pa u t Α' →
      CongrL_m585 D Δ Γ Α σ τ P (some (T, j, Pa)) u t Α'

/-- A list of closed lifetime variables is the image of a list of lifetimes. -/
theorem listOfOpt_m585 : ∀ {αs : List (Option LftVar)}, (∀ α ∈ αs, LftVar.ClosedIn [] α) →
    ∃ αs' : List (Option Lifetime), αs = αs'.map LftVar.ofOpt
  | [], _ => ⟨[], rfl⟩
  | α :: αs, h => by
      obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists (h α (by simp))
      obtain ⟨as, rfl⟩ := listOfOpt_m585 (αs := αs) fun x hx => h x (by simp [hx])
      exact ⟨a :: as, rfl⟩

/-- Reflexivity of the variance-indexed trans-free comparison. -/
theorem SubtypeVTF.refl_m585 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ : Ty} :
    SubtypeVTF D Δ Γ p τ τ := by
  cases p with
  | covariant => exact .covariant (.refl rfl)
  | contravariant => exact .contravariant (.refl rfl)
  | invariant => exact .invariant (.refl rfl) (.refl rfl)

/-- **Raising a covariant, non-call type argument of an ADT is a supertype at EVERY index**
    (Subtype-Adt; the lifetimes and the other arguments by reflexivity; m585I's `adtArgStep`). -/
theorem SubtypeTF.adtArgStep_m585 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} {j : Nat}
    {τ τ' : Ty} (hT : D.HasTypeDecl T T_d) (hj : τs[j]? = some τ)
    (hcov : T_d.tyVarVariance j = .covariant) (hnc : T_d.varIsCall j = false)
    (hsub : SubtypeTF D Δ Γ ∅ τ τ') (hwf : ∀ x ∈ τs, x.WellFormed D Δ)
    (hwf' : τ'.WellFormed D Δ) :
    SubtypeTF D Δ Γ Α (.adt T (αs.map LftVar.ofOpt) τs)
      (.adt T (αs.map LftVar.ofOpt) (τs.set j τ')) := by
  obtain ⟨hjl, hτ⟩ := List.getElem?_eq_some_iff.mp hj
  refine .adt (αs := αs) (αs' := αs) (τs := τs) (τs' := τs.set j τ') rfl rfl hT rfl
    (fun i hi => LftComp.refl_self) (by simp) (fun k hk => ?_) (fun k hk hcall => ?_)
    (fun k hk => ?_) (fun k hk => hwf _ (List.getElem_mem hk))
  · by_cases hkj : j = k
    · subst hkj
      simp only [List.getElem_set_self]
      rw [hcov, hτ]
      exact .covariant hsub
    · simp only [List.getElem_set_ne hkj]
      exact SubtypeVTF.refl_m585
  · by_cases hkj : j = k
    · subst hkj
      rw [hnc] at hcall
      exact absurd hcall (by decide)
    · simp only [List.getElem_set_ne hkj]
      exact SubtypeMV.refl_self
  · by_cases hkj : j = k
    · subst hkj
      simp only [List.getElem_set_self]
      exact hwf'
    · simp only [List.getElem_set_ne hkj]
      exact hwf _ (List.getElem_mem (by simpa using hk))

/-- An ADT with one argument replaced by a well-formed compatible one is well formed and
    compatible. -/
theorem Ty.adtSet_wf_m585 {D : DeclCtx} {Δ : TyVarCtx} {T : String} {αs : List (Option LftVar)}
    {τs : List Ty} {j : Nat} {τ τ' : Ty} (hj : τs[j]? = some τ)
    (hw : (Ty.adt T αs τs).WellFormed D Δ) (hw' : τ'.WellFormed D Δ) (hc : Compat D τ τ') :
    (Ty.adt T αs (τs.set j τ')).WellFormed D Δ ∧
      Compat D (.adt T αs τs) (.adt T αs (τs.set j τ')) := by
  obtain ⟨⟨T_d, hT, hlα, hlτ⟩, hτs, hcl⟩ := Ty.WellFormed.adt_iff.mp hw
  obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  refine ⟨Ty.WellFormed.adt_iff.mpr ⟨⟨T_d, hT, hlα, by simpa using hlτ⟩, fun x hx => ?_, hcl⟩, ?_⟩
  · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact hτs x hx
    · exact hw'
  · obtain ⟨αs', rfl⟩ := listOfOpt_m585 hcl
    refine .adt rfl rfl rfl (by simp) fun k hk => ?_
    by_cases hkj : j = k
    · subst hkj
      simpa using hc
    · rw [List.getElem_set_ne hkj]
      exact .refl

/-- An ADT with one argument replaced by a valid one is valid. -/
theorem Ty.adtSet_valid_m585 {Γ : LftCtx} {T : String} {αs : List (Option LftVar)}
    {τs : List Ty} {j : Nat} {τ' : Ty} (hv : Ty.ValidLifetimes Γ (.adt T αs τs))
    (hv' : τ'.ValidLifetimes Γ) : Ty.ValidLifetimes Γ (.adt T αs (τs.set j τ')) := by
  obtain ⟨h1, h2⟩ := Ty.ValidLifetimes_adt.mp hv
  refine Ty.ValidLifetimes_adt.mpr ⟨h1, fun x hx => ?_⟩
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h2 x hx
  · exact hv'

/-- Well-formedness descends to a location. -/
theorem Ty.AtL_m585.wellFormed {D : DeclCtx} {Δ : TyVarCtx} {σ u : Ty} {P : PathElems}
    {hop : Hop_m585} (h : Ty.AtL_m585 σ P hop u) (hw : σ.WellFormed D Δ) : u.WellFormed D Δ := by
  cases h with
  | x h => exact h.wellFormed hw
  | hop hA hj hin =>
      exact hin.wellFormed ((Ty.WellFormed.adt_iff.mp (hA.wellFormed hw)).2.1 _
        (List.mem_of_getElem? hj))

namespace Ty.ReplL_m585

/-- A replacement at a location reads the replaced node. -/
theorem read {σ u w σ' : Ty} {P : PathElems} {hop : Hop_m585}
    (h : Ty.ReplL_m585 σ P hop u w σ') : Ty.AtL_m585 σ P hop u := by
  cases h with
  | x h => exact .x h.read
  | hop hj hin hout => exact .hop hout.read hj hin.read

/-- A replacement at a location of a well-formed type by a well-formed compatible node is well
    formed and compatible. -/
theorem wf {D : DeclCtx} {Δ : TyVarCtx} {σ u w σ' : Ty} {P : PathElems} {hop : Hop_m585}
    (h : Ty.ReplL_m585 σ P hop u w σ') (hσ : σ.WellFormed D Δ) (hw : w.WellFormed D Δ)
    (hc : Compat D u w) : σ'.WellFormed D Δ ∧ Compat D σ σ' := by
  cases h with
  | x h => exact h.wf hσ hw hc
  | hop hj hin hout =>
      have hA := hout.read.wellFormed hσ
      have hτ : _ := (Ty.WellFormed.adt_iff.mp hA).2.1 _ (List.mem_of_getElem? hj)
      obtain ⟨h1, h2⟩ := hin.wf hτ hw hc
      obtain ⟨h3, h4⟩ := Ty.adtSet_wf_m585 hj hA h1 h2
      exact hout.wf hσ h3 h4

/-- A replacement at a location of a valid type by a valid node is valid. -/
theorem validLifetimes {Γ : LftCtx} {σ u w σ' : Ty} {P : PathElems} {hop : Hop_m585}
    (h : Ty.ReplL_m585 σ P hop u w σ') (hσ : σ.ValidLifetimes Γ) (hw : w.ValidLifetimes Γ) :
    σ'.ValidLifetimes Γ := by
  cases h with
  | x h => exact h.validLifetimes hσ hw
  | hop hj hin hout =>
      have hA := hout.read.allValid hσ
      have hτ := (Ty.ValidLifetimes_adt.mp hA).2 _ (List.mem_of_getElem? hj)
      exact hout.validLifetimes hσ (Ty.adtSet_valid_m585 hA (hin.validLifetimes hτ hw))

/-- **A one-node replacement at a covariant location whose node step holds at every index is a
    supertype at every index** (`BC.Ty.ReplX_m571A.subAny`, then Subtype-Adt at the hop). -/
theorem subAny {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {σ u w σ' : Ty} {P : PathElems}
    {hop : Hop_m585} (h : Ty.ReplL_m585 σ P hop u w σ') (hσ : σ.WellFormed D Δ)
    (hcov : CovH_m585 D hop) (hw : w.WellFormed D Δ) (hc : Compat D u w)
    (hu : ∀ Α, SubtypeTF D Δ Γ Α u w) : ∀ Α, SubtypeTF D Δ Γ Α σ σ' := by
  cases h with
  | x h => exact h.subAny hσ hu
  | @hop _ _ _ τ τ' _ _ T αs τs j hj hin hout =>
      have hA := hout.read.wellFormed hσ
      obtain ⟨⟨T_d, hT, -, -⟩, hτs, hcl⟩ := Ty.WellFormed.adt_iff.mp hA
      have hτ : τ.WellFormed D Δ := hτs _ (List.mem_of_getElem? hj)
      obtain ⟨hτ', -⟩ := hin.wf hτ hw hc
      obtain ⟨hc1, hc2⟩ := hcov T_d hT
      obtain ⟨αs', rfl⟩ := listOfOpt_m585 hcl
      exact hout.subAny hσ fun Α =>
        SubtypeTF.adtArgStep_m585 hT hj hc1 hc2 (hin.subAny hτ hu ∅) hτs hτ'

/-- A replacement inside the node replaced along an extended path. -/
theorem append {σ n n' u w σ' : Ty} {P Q : PathElems} {hop : Hop_m585}
    (h : Ty.ReplX_m571A σ P n n' σ') (h' : Ty.ReplL_m585 n Q hop u w n') :
    Ty.ReplL_m585 σ (P ++ Q) hop u w σ' := by
  cases h' with
  | x h' => exact .x (h.append_m585 h')
  | hop hj hin hout => exact .hop hj hin (h.append_m585 hout)

end Ty.ReplL_m585

namespace CongrL_m585

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- **The two-sided rebuild of a congruent decomposition down to a location** (both replaced nodes
    well formed and compatible with the leaves they replace). -/
theorem replace2 {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems} {hop : Hop_m585}
    (h : CongrL_m585 D Δ Γ Α σ τ P hop u t Α') {w' τ' : Ty}
    (ht : Ty.ReplL_m585 τ P hop t w' τ') {w σ' : Ty} (hr : Ty.ReplL_m585 σ P hop u w σ')
    (hww : w.WellFormed D Δ) (hww' : w'.WellFormed D Δ) (hcu : Compat D u w)
    (hct : Compat D t w') (hw : SubtypeTF D Δ Γ Α' w w') : SubtypeTF D Δ Γ Α σ' τ' := by
  cases h with
  | x h =>
      cases ht with
      | x ht =>
          cases hr with
          | x hr => exact h.replace2 ht hr hw
  | @hop _ Α₁ _ _ _ _ _ _ T T_d αs αs' τs τs' j σj τj hT hgs hgt hcov hnc hlenα hlft hlenτ hargs
      hcall hwτ' hwτ hout hin =>
      cases ht with
      | @hop _ _ _ τ₁ τ₁' _ _ _ αsT τsT _ hg' hin' hout' =>
          obtain ⟨-, hαT, hτT⟩ := Ty.adt.inj (hout.readT_m585.det_m585 hout'.read).symm
          subst αsT τsT
          rw [hgt] at hg'
          cases hg'
          cases hr with
          | @hop _ _ _ σ₁ σ₁' _ _ _ αsS τsS _ hg hin'' hout'' =>
              obtain ⟨-, hαS, hτS⟩ := Ty.adt.inj (hout.readS_m585.det_m585 hout''.read).symm
              subst αsS τsS
              rw [hgs] at hg
              cases hg
              obtain ⟨hjs, hσjEq⟩ := List.getElem?_eq_some_iff.mp hgs
              obtain ⟨hjt, hτjEq⟩ := List.getElem?_eq_some_iff.mp hgt
              have hσjwf : σj.WellFormed D Δ := hσjEq ▸ hwτ j hjs
              have hτjwf : τj.WellFormed D Δ := hτjEq ▸ hwτ' j hjt
              obtain ⟨hσ₁wf, -⟩ := hin''.wf hσjwf hww hcu
              obtain ⟨hτ₁wf, -⟩ := hin'.wf hτjwf hww' hct
              have hsub := hin.replace2 hin' hin'' hw
              refine hout.replace2 hout' hout'' (.adt (αs := αs) (αs' := αs')
                (τs := τs.set j σ₁') (τs' := τs'.set j τ₁') rfl rfl hT hlenα hlft
                (by simp [hlenτ]) (fun k hk => ?_) (fun k hk hk' => ?_) (fun k hk => ?_)
                (fun k hk => ?_))
              · have hk' : k < τs.length := by simpa using hk
                by_cases hkj : j = k
                · subst hkj
                  simp only [List.getElem_set_self]
                  rw [hcov]
                  exact .covariant hsub
                · simp only [List.getElem_set_ne hkj]
                  exact hargs k hk'
              · have hk2 : k < τs.length := by simpa using hk
                by_cases hkj : j = k
                · subst hkj
                  rw [hnc] at hk'
                  exact absurd hk' (by decide)
                · simp only [List.getElem_set_ne hkj]
                  exact hcall k hk2 hk'
              · by_cases hkj : j = k
                · subst hkj
                  simp only [List.getElem_set_self]
                  exact hτ₁wf
                · simp only [List.getElem_set_ne hkj]
                  exact hwτ' k (by simpa using hk)
              · by_cases hkj : j = k
                · subst hkj
                  simp only [List.getElem_set_self]
                  exact hσ₁wf
                · simp only [List.getElem_set_ne hkj]
                  exact hwτ k (by simpa using hk)

/-- The leaf of a congruent decomposition down to a location. -/
theorem leaf {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems} {hop : Hop_m585}
    (h : CongrL_m585 D Δ Γ Α σ τ P hop u t Α') : SubtypeTF D Δ Γ Α' u t := by
  cases h with
  | x h => exact h.leaf
  | hop _ _ _ _ _ _ _ _ _ _ _ _ _ hin => exact hin.leaf

/-- The covariance of the hop of a congruent decomposition. -/
theorem covH {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems} {hop : Hop_m585}
    (h : CongrL_m585 D Δ Γ Α σ τ P hop u t Α') : CovH_m585 D hop := by
  cases h with
  | x _ => trivial
  | hop hT _ _ hcov hnc _ _ _ _ _ _ _ _ _ =>
      intro T_d' hT'
      cases hT.unique hT'
      exact ⟨hcov, hnc⟩

end CongrL_m585

end BorrowCheck.BC

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ### LLBCα paths through live reservations (RESERVATION levels are path steps) -/

/-- Proof-only (round m587B; m585I's `SLPathRX`): **a path through structural heads, fake mutable
    loans, shared loans and the CONTENT of live reserved loans `RL(true)`** — `Value.SLPathFP`
    segments joined at `RL(true)` nodes, whose content is the CURRENT of their BC view
    (`.resLoan α τ_p v_c.toBC β …`), entered by the X-path element `.deref` (`resCurL`). -/
inductive Value.SLPathRX_m585 : Value → PathElems → BC.PathElems → Prop
  | fp {v : Value} {P : PathElems} {P' : BC.PathElems} :
      v.SLPathFP P P' → Value.SLPathRX_m585 v P P'
  | rl {v c : Value} {P Q : PathElems} {P' Q' : BC.PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p : BC.Ty} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty} :
      v.SLPathFP P P' → Read v P (.resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f τs) →
      Value.SLPathRX_m585 c Q Q' → Value.SLPathRX_m585 v (P ++ .loan :: Q) (P' ++ .deref :: Q')

namespace Value.SLPathRX_m585

/-- The path is a loan spine. -/
theorem loanSpine {v : Value} {P : PathElems} {P' : BC.PathElems}
    (h : v.SLPathRX_m585 P P') : v.LoanSpineAlong false P := by
  induction h with
  | fp h => exact h.loanSpine
  | rl hP hr _ ih => exact Value.LoanSpineAlong.append_m518B _ hP.loanSpine hr ih

/-- A read along the path is a read of the BC view along `P'` (an extended path). -/
theorem read_toBC {v : Value} {P : PathElems} {P' : BC.PathElems}
    (h : v.SLPathRX_m585 P P') : ∀ {r : Value}, Read v P r → BC.Ty.AtX_m571A v.toBC P' r.toBC := by
  induction h with
  | fp h => exact fun hr => BC.Ty.AtX_m571A.ofFP (h.read_toBC hr)
  | rl hP hrl _ ih =>
      intro r hr
      obtain ⟨m, hm, hmr⟩ := hr.split
      cases Read.det hm hrl
      obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hmr
      simp only [Value.childAt, Option.some.injEq] at hc'
      subst hc'
      refine (BC.Ty.AtX_m571A.ofFP (hP.read_toBC hrl)).append ?_
      simp only [Value.toBC]
      exact .resCurL (ih hcr)

/-- A write along the path is a replacement of the BC view along `P'` (an extended one). -/
theorem write_toBC {v : Value} {P : PathElems} {P' : BC.PathElems}
    (h : v.SLPathRX_m585 P P') : ∀ {old new out : Value}, Read v P old → Write v P new out →
      BC.Ty.ReplX_m571A v.toBC P' old.toBC new.toBC out.toBC := by
  induction h with
  | fp h => exact fun hr hw => BC.Ty.ReplX_m571A.ofFP (h.write_toBC hr hw)
  | rl hP hrl _ ih =>
      intro old new out hr hw
      obtain ⟨m, hm, hmr⟩ := hr.split
      cases Read.det hm hrl
      obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hmr
      simp only [Value.childAt, Option.some.injEq] at hc'
      subst hc'
      obtain ⟨m₁, m₁', hm₁, hw₁, hw₀⟩ := hw.split
      cases Read.det hm₁ hrl
      cases hw₁ with
      | resLoan hv hp ho hin =>
          cases hv
          cases hp
          subst ho
          refine BC.Ty.ReplX_m571A.appendFP (hP.write_toBC hrl hw₀) ?_
          simp only [Value.toBC]
          exact .resCurL (ih hcr hin)
      | _ => simp_all

/-- A loan spine of a value whose sets of variants are guarded is a path through live
    reservations. -/
theorem ofLoanSpine : ∀ (m : Nat) {v : Value} {P : PathElems}, P.length < m →
    v.LoanSpineAlong false P → v.VariantsGuarded_m637 → ∃ P', v.SLPathRX_m585 P P'
  | 0, _, _, hlen, _, _ => absurd hlen (Nat.not_lt_zero _)
  | m + 1, v, P, hlen, h, hg => by
      rcases Value.LoanSpineAlong.splitRes_m515I P v h hg with ⟨P', hP⟩ |
        ⟨R₁, R₂, R₁', ℓ, a₀, a, σ_p, w, vis, b₀, b, σ_f, σs, rfl, hR₁, hrl, hR₂⟩
      · exact ⟨P', .fp hP⟩
      · have hlen' : R₂.length < m := by
          simp only [List.length_append, List.length_cons] at hlen
          omega
        obtain ⟨R₂', h₂⟩ := ofLoanSpine m hlen' hR₂ fun Q T n τs vs V hr =>
          hg (R₁ ++ .loan :: Q) T n τs vs V (Read.throughRes_m515I hrl hr)
        exact ⟨_, .rl hR₁ hrl h₂⟩

end Value.SLPathRX_m585

/-! ### Locations in activated nodes -/

/-- The BC view (header) of a re-chosen activated node is the replacement of the old one at a
    location inside the header's current / future (`loan`). -/
theorem Value.replL_toBC_m585 {X : Value} {σ u w τ' : BC.Ty} {P : BC.PathElems}
    {hop : BC.Hop_m585} (hs : X.actStored = some σ) (h : BC.Ty.ReplL_m585 X.comp_m571A P hop u w τ') :
    BC.Ty.ReplL_m585 X.toBC (.loan :: P) hop u w (X.setComp_m571A τ').toBC :=
  BC.Ty.ReplL_m585.append (P := [.loan]) (Value.replX_toBC_m571A hs .nil) h

/-- The stored type of a re-chosen activated node is the replacement of the old one at a location
    behind `compStep`. -/
theorem Value.replL_stored_m585 {X : Value} {σ u w τ' : BC.Ty} {P : BC.PathElems}
    {hop : BC.Hop_m585} (hs : X.actStored = some σ) (h : BC.Ty.ReplL_m585 X.comp_m571A P hop u w τ') :
    ∃ σ', (X.setComp_m571A τ').actStored = some σ' ∧
      BC.Ty.ReplL_m585 σ (X.compStep_m571A :: P) hop u w σ' := by
  obtain ⟨σ', hs', hr⟩ := Value.replX_stored_m571A (P := []) hs (.nil (σ := X.comp_m571A) (w := τ'))
  exact ⟨σ', hs', BC.Ty.ReplL_m585.append (P := [X.compStep_m571A]) hr h⟩

/-! ### The generalised DR-RUN chain -/

/-- Proof-only (round m587B; design `reports/bc3-wI-m585.md` cp. 3.4): **a generalised DR-RUN chain
    below a node `V`** (state-free: indices given), the dead image `t_M = &r mut (PM | CM)` FIXED (a
    parameter: every level's re-chosen node `V'` is determined by it), the violator's value `Mv` at
    the path `PV` below `V`, `V`'s own stale image `uV` of `M` at the location `(LV, hop)` of `V`'s BC
    view (its header). Levels:
    * ACT (an activated reserved borrow / loan `X`, re-chosen at its component, `Value.comp_m571A`,
      `uX ↦ t_M` at the location `(P₀, hop)`, `X' = X.setComp_m571A τ'`):
      - `actLeaf`: `M` at an `SLPathFP` path of `X`'s content, `X`'s stored typing decomposed by
        congruences down to `M` (terminal: the activated (R) `⊥`-wrap of `M` at `X'`);
      - `actNode`: the next level `Y` (activated or a fold) at an `SLPathRX_m585` path of `X`'s
        content (RESERVATION levels crossed), `X`'s stored typing decomposed THROUGH `Y`'s view down
        to `Y`'s own stale image `uY` of `M` (`BC.CongrL_m585`: with a fold hop when `Y`'s image lies in
        a fold's header argument);
    * FOLD (an unanchored fold `K = T<αs, τs>{vs}` hiding `ηs`, re-chosen at its header argument `j`
      — covariant, non-call — `uK ↦ t_M` at `Pa`: RELAX-DEAD; its view location is the hop
      `(T, j, Pa)`):
      - `foldLeaf`: `M` at an `SLPathFP` path of the field `k`, and the DEAD-RIGHT-F data of `M` in
        the re-headed field (the descent target `t_M`, the rebuild, `M` forgettable and compatible);
      - `foldNode`: the next level `Y` at a loan spine of the field `k`, and the field ACCEPTANCE of
        `Y'` against the re-headed field type (semantic, as m578A's `Env.DrRunFD_m576A`).
    At every level NF-IMG (the stale image forgettable at some index) and the image compatible with
    `t_M`. -/
inductive Env.DrChainG_m585 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Mv : Value)
    (r : Option Lifetime) (PM CM : BC.Ty) :
    BC.LftSet → Value → Value → PathElems → BC.PathElems → BC.Hop_m585 → BC.Ty → Prop
  | actLeaf {Ι Β Α₁ : BC.LftSet} {X cX : Value} {σX τ' : BC.Ty} {PX : PathElems}
      {P₀ : BC.PathElems} {rX : Option Lifetime} {τmp τmc : BC.Ty} :
      X.actStored = some σX → X.childAt .loan = some cX →
      cX.SLPathFP PX (X.compStep_m571A :: P₀) →
      BC.CongrX_m571A D Δ.toBC Γh Ι cX.toBC σX (X.compStep_m571A :: P₀) Mv.toBC
        (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) Β →
      BC.Forgettable D Δ.toBC Γh Α₁ false (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) →
      BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      BC.Ty.ReplX_m571A X.comp_m571A P₀ (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τ' →
      Env.DrChainG_m585 D Δ Γh Mv r PM CM Ι X (X.setComp_m571A τ') (.loan :: PX) (.loan :: P₀) none
        (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
  | actNode {Ι Β Α₁ : BC.LftSet} {X cX Y Y' : Value} {σX τ' uY : BC.Ty} {SY PY : PathElems}
      {SY' P₀ LY : BC.PathElems} {hop : BC.Hop_m585} {rX : Option Lifetime} {τmp τmc : BC.Ty} :
      X.actStored = some σX → X.childAt .loan = some cX →
      cX.SLPathRX_m585 SY SY' → Read cX SY Y →
      X.compStep_m571A :: P₀ = SY' ++ LY →
      BC.CongrL_m585 D Δ.toBC Γh Ι cX.toBC σX (X.compStep_m571A :: P₀) hop uY
        (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) Β →
      BC.Forgettable D Δ.toBC Γh Α₁ false (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) →
      BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      BC.Ty.ReplL_m585 X.comp_m571A P₀ hop (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τ' →
      Env.DrChainG_m585 D Δ Γh Mv r PM CM (Value.alphaAt Γh Ι cX SY) Y Y' PY LY hop uY →
      Env.DrChainG_m585 D Δ Γh Mv r PM CM Ι X (X.setComp_m571A τ') (.loan :: (SY ++ PY))
        (.loan :: P₀) hop (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
  | foldLeaf {Ι Α' Α₁ : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)}
      {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {j k : Nat}
      {τj τj' : BC.Ty} {Pa : BC.PathElems} {rK : Option Lifetime} {τmp τmc : BC.Ty} {f : Value}
      {Q : PathElems} {Q' : BC.PathElems} :
      τs[j]? = some τj → BC.Ty.ReplX_m571A τj Pa (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τj' →
      BC.CovH_m585 D (some (T, j, Pa)) →
      BC.Forgettable D Δ.toBC Γh Α₁ false (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc) →
      BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      vs[k]? = some f → f.SLPathFP Q Q' → Read f Q Mv →
      (∀ T_d, D.HasTypeDecl T T_d →
        ∃ hk' : k < (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some)).length,
          BC.SubtypeTF.DescTgt_m186B D Δ.toBC
            (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some))[k]
            (.mutBorrow (BC.LftVar.ofOpt r) PM CM) ∧
          (∀ w' σ', BC.Ty.LoanReplaceFP f.toBC Q' Mv.toBC w' σ' →
            BC.SubtypeTF D Δ.toBC Γh Α' w' (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
            BC.SubtypeTF D Δ.toBC Γh Ι σ'
              (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some))[k]) ∧
          BC.Forgettable D Δ.toBC Γh Α' false Mv.toBC ∧
          BC.Compat D Mv.toBC (.mutBorrow (BC.LftVar.ofOpt r) PM CM)) →
      Env.DrChainG_m585 D Δ Γh Mv r PM CM Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ) (.field k :: Q) []
        (some (T, j, Pa)) (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
  | foldNode {Ι Α₁ : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {j k : Nat}
      {τj τj' uY : BC.Ty} {Pa LY : BC.PathElems} {hopY : BC.Hop_m585} {rK : Option Lifetime}
      {τmp τmc : BC.Ty} {f Y Y' : Value} {P PY : PathElems} :
      τs[j]? = some τj → BC.Ty.ReplX_m571A τj Pa (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τj' →
      BC.CovH_m585 D (some (T, j, Pa)) →
      BC.Forgettable D Δ.toBC Γh Α₁ false (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc) →
      BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      vs[k]? = some f → f.LoanSpineAlong false P → Read f P Y →
      (∀ f', Write f P Y' f' → ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some)).length),
          BC.Subtype D Δ.toBC Γh Ι f'.toBC
            (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some))[k]) →
      Env.DrChainG_m585 D Δ Γh Mv r PM CM (Value.alphaAt Γh Ι f P) Y Y' PY LY hopY uY →
      Env.DrChainG_m585 D Δ Γh Mv r PM CM Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ) (.field k :: (P ++ PY)) []
        (some (T, j, Pa)) (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)

namespace Env.DrChainG_m585

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {Mv : Value} {r : Option Lifetime}
  {PM CM : BC.Ty}

/-- **The shape of a level**: an ACT level (activated node, its component re-chosen at a location
    behind its header's `loan`) or a FOLD level (an unanchored fold re-headed at an argument); its
    stale image a forgettable mutable-borrow type compatible with `t_M`. -/
theorem shape {Ι : BC.LftSet} {V V' : Value} {PV : PathElems} {LV : BC.PathElems}
    {hop : BC.Hop_m585} {uV : BC.Ty}
    (h : Env.DrChainG_m585 D Δ Γh Mv r PM CM Ι V V' PV LV hop uV) :
    (∃ rV τmp τmc, uV = .mutBorrow (BC.LftVar.ofOpt rV) τmp τmc) ∧ (∃ Α₁, BC.Forgettable D Δ.toBC Γh Α₁ false uV) ∧
    BC.Compat D uV (.mutBorrow (BC.LftVar.ofOpt r) PM CM) ∧ BC.CovH_m585 D hop ∧
    ((∃ (σV : BC.Ty) (cV : Value) (P₀ : BC.PathElems) (τ' : BC.Ty) (PV₁ : PathElems),
        V.actStored = some σV ∧ V.childAt .loan = some cV ∧ LV = .loan :: P₀ ∧ PV = .loan :: PV₁ ∧
        BC.Ty.ReplL_m585 V.comp_m571A P₀ hop uV (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τ' ∧
        V' = V.setComp_m571A τ') ∨
      (∃ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty)
          (vs : List Value) (ηs : List Lifetime) (φ : Bool) (j : Nat) (τj τj' : BC.Ty)
          (Pa : BC.PathElems) (k : Nat) (PV₁ : PathElems),
        V = .adt T n false (some (αs, θ)) τs vs ηs none φ ∧
        V' = .adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ ∧ LV = [] ∧
        hop = some (T, j, Pa) ∧ PV = .field k :: PV₁ ∧ τs[j]? = some τj ∧
        BC.Ty.ReplX_m571A τj Pa uV (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τj')) := by
  cases h with
  | actLeaf hs hc _ _ hf hcomp hrep =>
      exact ⟨⟨_, _, _, rfl⟩, ⟨_, hf⟩, hcomp, trivial, .inl ⟨_, _, _, _, _, hs, hc, rfl, rfl, .x hrep, rfl⟩⟩
  | actNode hs hc _ _ _ hcg hf hcomp hrep _ =>
      exact ⟨⟨_, _, _, rfl⟩, ⟨_, hf⟩, hcomp, hcg.covH, .inl ⟨_, _, _, _, _, hs, hc, rfl, rfl, hrep, rfl⟩⟩
  | foldLeaf hj hrep hcov hf hcomp _ _ _ _ =>
      exact ⟨⟨_, _, _, rfl⟩, ⟨_, hf⟩, hcomp, hcov,
        .inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, hj, hrep⟩⟩
  | foldNode hj hrep hcov hf hcomp _ _ _ _ _ =>
      exact ⟨⟨_, _, _, rfl⟩, ⟨_, hf⟩, hcomp, hcov,
        .inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, hj, hrep⟩⟩

/-- **The view of a re-chosen level** is the replacement of the old view at the level's location. -/
theorem view {Ι : BC.LftSet} {V V' : Value} {PV : PathElems} {LV : BC.PathElems}
    {hop : BC.Hop_m585} {uV : BC.Ty}
    (h : Env.DrChainG_m585 D Δ Γh Mv r PM CM Ι V V' PV LV hop uV) :
    BC.Ty.ReplL_m585 V.toBC LV hop uV (.mutBorrow (BC.LftVar.ofOpt r) PM CM) V'.toBC := by
  obtain ⟨-, -, -, -, ⟨σV, cV, P₀, τ', PV₁, hs, -, rfl, -, hrep, rfl⟩ |
    ⟨T, n, αs, θ, τs, vs, ηs, φ, j, τj, τj', Pa, k, PV₁, rfl, rfl, rfl, rfl, -, hj, hrep⟩⟩ := h.shape
  · exact Value.replL_toBC_m585 hs hrep
  · rw [Value.toBC_adt_folded_m460A, Value.toBC_adt_folded_m460A]
    exact .hop hj hrep .nil

end Env.DrChainG_m585

/-! ### The top data and the leftovers -/

/-- Proof-only (round m587B): **the generalised DR-RUN datum below a GOOD ACTIVATED container** — the
    container `u` read at `Q` (stored type `τ_s`, content `c`), the top level `V` at the loan spine `S`
    of `c`, `M` at `PV` below it: a generalised chain from `V` with a dead image `t_M` (well formed,
    valid, naming lifetimes of `τ_s`, its region below `M`'s view or dead), and the container's
    re-check of the re-chosen `V'`. -/
def Env.DrRunDGA_m585 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q : PathElems) (c : Value) (τ_s : BC.Ty) (S : PathElems) (V : Value) (PV : PathElems)
    (Mv : Value) (a : Lifetime) : Prop :=
  ∃ (r : Option Lifetime) (PM CM : BC.Ty) (V' : Value) (LV : BC.PathElems) (hop : BC.Hop_m585)
    (uV : BC.Ty),
    Env.DrChainG_m585 D Δ (Env.hctx Γ Ω) Mv r PM CM
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c S) V V' PV LV hop uV ∧
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC ∧
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).ValidLifetimes (Env.hctx Γ Ω) ∧
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).lifetimes ⊆ τ_s.lifetimes ∧
    (BC.LftLe (Env.hctx Γ Ω) r (some a) ∨ BC.LftDead (Env.hctx Γ Ω) r) ∧
    ∀ c', Write c S V' c' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s

/-- Proof-only (round m587B): **the generalised DR-RUN datum below a FOLD-FIELD container** — the
    field `f` (`k`) of the unanchored fold read at `Q₀`, the top level `V` at the loan spine `S` of
    `f`: a generalised chain from `V`, a dead image naming lifetimes of the field type, and the
    field's re-check of `V'` (m578A's `Env.DrRunFD_m576A` with the generalised chain). -/
def Env.DrRunDGF_m585 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (τs : List BC.Ty)
    (ηs : List Lifetime) (k : Nat) (f : Value) (S : PathElems) (V : Value) (PV : PathElems)
    (Mv : Value) (a : Lifetime) : Prop :=
  ∃ (r : Option Lifetime) (PM CM : BC.Ty) (V' : Value) (LV : BC.PathElems) (hop : BC.Hop_m585)
    (uV : BC.Ty),
    Env.DrChainG_m585 D Δ (Env.hctx Γ Ω) Mv r PM CM
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f S) V V' PV LV hop uV ∧
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC ∧
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).ValidLifetimes (Env.hctx Γ Ω) ∧
    (∃ (T_d : BC.TypeDecl) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      D.HasTypeDecl T T_d ∧ (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).lifetimes ⊆
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes) ∧
    (BC.LftLe (Env.hctx Γ Ω) r (some a) ∨ BC.LftDead (Env.hctx Γ Ω) r) ∧
    ∀ f', Write f S V' f' → ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

end BorrowCheck.LLBCA


/-! ## Round m595A: round E2's local extensions of the generalised chain

`reports/bc3-wA-m595.md`; plan `reports/bc3-wI-m592.md` (round E2). Additive: nothing above changes.
* E-PEEL: the two-path congruence `BC.CongrP_m595A` (one-sided loan peels, ReservedBorrow-Right and
  the ACTIVATION conversion; `BC.CongrX_m571A` embeds, `ofX`);
* E-MULTIHOP: multi-hop locations `BC.Ty.AtLs_m595A` / `BC.Ty.ReplLs_m595A` and the two-path
  multi-hop decomposition `BC.CongrLs_m595A` (`BC.CongrL_m585` embeds, `ofL`);
* E-CALL: the `fnptr`-mode side (`BC.Ty.ReplX_m571A.subAnyM_m595A`, `BC.Ty.ReplLs_m595A.subAnyM`,
  `.subAnyC`, `BC.CongrXM_m595A`, `BC.CongrLs_m595A.replace2Call_m595A`,
  `Env.relaxArgDataC_m595A`);
* E-LP: `BC.SubtypeTF.adtLftStep_m595A`, `BC.AdtLeaf_m595A.setLft`, `Env.relaxLftData_m595A`;
* NF-IMG / DR-RUN-C: the node step `BC.NodeStep_m595A` (forgettable ∨ every index),
  `BC.SubtypeTF.mbCongDead_m595A`;
* E-FIELD: `Env.foldFieldRaise_m595A`, `Value.SLPathRX_m585.recheckSelf_m595A`;
* E-RLT and the generic re-check: `Value.SLPathRX_m585.recheck_m595A`, `.recheckBot_m595A`;
* the chain `Env.DrChainG2_m595A` (`Env.DrChainG_m585.toG2_m595A`, `.shape`, `.view`). -/

namespace BorrowCheck.BC

/-- Two-path congruence (E-PEEL). -/
inductive CongrP_m595A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    LftSet → Ty → Ty → PathElems → PathElems → Ty → Ty → LftSet → Prop
  | nil {Α : LftSet} {σ τ : Ty} : SubtypeTF D Δ Γ Α σ τ → CongrP_m595A D Δ Γ Α σ τ [] [] σ τ Α
  | box {Α Α' : LftSet} {σ τ u t : Ty} {Ps Pt : PathElems} :
      CongrP_m595A D Δ Γ Α σ τ Ps Pt u t Α' →
      CongrP_m595A D Δ Γ Α (.box σ) (.box τ) (.deref :: Ps) (.deref :: Pt) u t Α'
  | mutBorrow {Α Α' : LftSet} {α β : Option Lifetime} {τ_p τ'_p σ τ u t : Ty} {Ps Pt : PathElems} :
      LftGe Γ α β → SubtypeTF D Δ Γ ∅ τ'_p τ_p → Ty.WellFormed D Δ τ'_p →
      CongrP_m595A D Δ Γ (LftSet.filterLe Γ α Α) σ τ Ps Pt u t Α' →
      CongrP_m595A D Δ Γ Α (.mutBorrow (LftVar.ofOpt α) τ_p σ) (.mutBorrow (LftVar.ofOpt β) τ'_p τ)
        (.deref :: Ps) (.deref :: Pt) u t Α'
  | tuple {Α Α' : LftSet} {τs τs' : List Ty} {i : Nat} {σ τ u t : Ty} {Ps Pt : PathElems} :
      τs[i]? = some σ → τs'[i]? = some τ → (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), SubtypeTF D Δ Γ Α τs[j] τs'[j]) →
      CongrP_m595A D Δ Γ Α σ τ Ps Pt u t Α' →
      CongrP_m595A D Δ Γ Α (.tuple τs) (.tuple τs') (.field i :: Ps) (.field i :: Pt) u t Α'
  | cons {Α Α' : LftSet} {T : String} {n : Nat} {τs τs' υs υs' : List Ty} {k : Nat}
      {σ τ u t : Ty} {Ps Pt : PathElems} :
      υs[k]? = some σ → υs'[k]? = some τ → (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlen : υs.length = υs'.length) →
      (∀ j (hj : j < υs.length), SubtypeTF D Δ Γ Α υs[j] υs'[j]) →
      (∀ j (hj : j < τs'.length), Ty.WellFormed D Δ τs'[j]) →
      CongrP_m595A D Δ Γ Α σ τ Ps Pt u t Α' →
      CongrP_m595A D Δ Γ Α (.cons T n τs υs) (.cons T n τs' υs') (.field k :: Ps) (.field k :: Pt)
        u t Α'
  | mutLoan {Α Α' : LftSet} {α β : Option Lifetime} {σ τ u t : Ty} {Ps Pt : PathElems} :
      LftLe Γ α β → CongrP_m595A D Δ Γ Α σ τ Ps Pt u t Α' →
      CongrP_m595A D Δ Γ Α (.mutLoan (LftVar.ofOpt α) σ) (.mutLoan (LftVar.ofOpt β) τ)
        (.loan :: Ps) (.loan :: Pt) u t Α'
  | shrLoan {Α Α' : LftSet} {α β : Option Lifetime} {σ τ u t : Ty} {Ps Pt : PathElems} :
      LftLe Γ α β → CongrP_m595A D Δ Γ (insert β Α) σ τ Ps Pt u t Α' →
      CongrP_m595A D Δ Γ Α (.shrLoan (LftVar.ofOpt α) σ) (.shrLoan (LftVar.ofOpt β) τ)
        (.loan :: Ps) (.loan :: Pt) u t Α'
  | ite0 {Α Α' : LftSet} {s : SymbolicId} {σ₀ σ₁ τ₀ τ₁ u t : Ty} {Ps Pt : PathElems} :
      SubtypeTF D Δ Γ Α σ₁ τ₁ → CongrP_m595A D Δ Γ Α σ₀ τ₀ Ps Pt u t Α' →
      CongrP_m595A D Δ Γ Α (.ifThenElse s σ₀ σ₁) (.ifThenElse s τ₀ τ₁) (.field 0 :: Ps)
        (.field 0 :: Pt) u t Α'
  | ite1 {Α Α' : LftSet} {s : SymbolicId} {σ₀ σ₁ τ₀ τ₁ u t : Ty} {Ps Pt : PathElems} :
      SubtypeTF D Δ Γ Α σ₀ τ₀ → CongrP_m595A D Δ Γ Α σ₁ τ₁ Ps Pt u t Α' →
      CongrP_m595A D Δ Γ Α (.ifThenElse s σ₀ σ₁) (.ifThenElse s τ₀ τ₁) (.field 1 :: Ps)
        (.field 1 :: Pt) u t Α'
  | resCur {Α Α' : LftSet} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f u t : Ty}
      {Ps Pt : PathElems} :
      LftLe Γ α α' → LftGe Γ β β' → SubtypeTF D Δ Γ ∅ τ'_f τ_f → Ty.WellFormed D Δ τ'_f →
      CongrP_m595A D Δ Γ (LftSet.filterLe Γ β Α) τ_p τ'_p Ps Pt u t Α' →
      CongrP_m595A D Δ Γ Α (.resBorrow (LftVar.ofOpt α) τ_p (LftVar.ofOpt β) τ_f)
        (.resBorrow (LftVar.ofOpt α') τ'_p (LftVar.ofOpt β') τ'_f) (.loan :: Ps) (.loan :: Pt) u t Α'
  | resFut {Α Α' : LftSet} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f u t : Ty}
      {Ps Pt : PathElems} :
      LftGe Γ α α' → LftLe Γ β β' → SubtypeTF D Δ Γ ∅ τ'_p τ_p →
      SubtypeTF D Δ Γ (LftSet.filterLe Γ α Α) τ_c τ'_c → Ty.WellFormed D Δ τ'_p →
      CongrP_m595A D Δ Γ Α τ_f τ'_f Ps Pt u t Α' →
      CongrP_m595A D Δ Γ Α (.resLoan (LftVar.ofOpt α) τ_p τ_c (LftVar.ofOpt β) τ_f)
        (.resLoan (LftVar.ofOpt α') τ'_p τ'_c (LftVar.ofOpt β') τ'_f) (.loan :: Ps) (.loan :: Pt) u t Α'
  | resCurL {Α Α' : LftSet} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f u t : Ty}
      {Ps Pt : PathElems} :
      LftGe Γ α α' → LftLe Γ β β' → SubtypeTF D Δ Γ ∅ τ'_p τ_p →
      SubtypeTF D Δ Γ Α τ_f τ'_f → Ty.WellFormed D Δ τ'_p →
      CongrP_m595A D Δ Γ (LftSet.filterLe Γ α Α) τ_c τ'_c Ps Pt u t Α' →
      CongrP_m595A D Δ Γ Α (.resLoan (LftVar.ofOpt α) τ_p τ_c (LftVar.ofOpt β) τ_f)
        (.resLoan (LftVar.ofOpt α') τ'_p τ'_c (LftVar.ofOpt β') τ'_f) (.deref :: Ps) (.deref :: Pt)
        u t Α'
  | mutLoanDL {Α Α' : LftSet} {α : Option Lifetime} {σ τ u t : Ty} {Ps Pt : PathElems} :
      LftDead Γ α → CongrP_m595A D Δ Γ Α σ τ Ps Pt u t Α' →
      CongrP_m595A D Δ Γ Α (.mutLoan (LftVar.ofOpt α) σ) τ (.loan :: Ps) Pt u t Α'
  | shrLoanDL {Α Α' : LftSet} {α : Option Lifetime} {σ τ u t : Ty} {Ps Pt : PathElems} :
      LftDead Γ α → CongrP_m595A D Δ Γ Α σ τ Ps Pt u t Α' →
      CongrP_m595A D Δ Γ Α (.shrLoan (LftVar.ofOpt α) σ) τ (.loan :: Ps) Pt u t Α'
  | shrLoanSub {Α Α' : LftSet} {α β : Option Lifetime} {σ τ u t : Ty} {Ps Pt : PathElems} :
      β ∈ Α → LftLe Γ α β → CongrP_m595A D Δ Γ Α σ τ Ps Pt u t Α' →
      CongrP_m595A D Δ Γ Α (.shrLoan (LftVar.ofOpt α) σ) τ (.loan :: Ps) Pt u t Α'
  | mutLoanR {Α Α' : LftSet} {α : Option Lifetime} {σ τ u t : Ty} {Ps Pt : PathElems} :
      CongrP_m595A D Δ Γ Α σ τ Ps Pt u t Α' →
      CongrP_m595A D Δ Γ Α σ (.mutLoan (LftVar.ofOpt α) τ) Ps (.loan :: Pt) u t Α'
  | shrLoanR {Α Α' : LftSet} {α : Option Lifetime} {σ τ u t : Ty} {Ps Pt : PathElems} :
      CongrP_m595A D Δ Γ (insert α Α) σ τ Ps Pt u t Α' →
      CongrP_m595A D Δ Γ Α σ (.shrLoan (LftVar.ofOpt α) τ) Ps (.loan :: Pt) u t Α'
  | resBorrowR {Α Α' : LftSet} {α β : Option Lifetime} {σ τ_p τ_f u t : Ty} {Ps Pt : PathElems} :
      CongrP_m595A D Δ Γ Α σ (.mutBorrow (LftVar.ofOpt β) τ_f τ_p) Ps (.deref :: Pt) u t Α' →
      Ty.WellFormed D Δ τ_f →
      CongrP_m595A D Δ Γ Α σ (.resBorrow (LftVar.ofOpt α) τ_p (LftVar.ofOpt β) τ_f) Ps (.loan :: Pt)
        u t Α'
  | resBorrowL {Α Α' : LftSet} {α β : Option Lifetime} {τ τ_p τ_f u t : Ty} {Ps Pt : PathElems} :
      LftDead Γ α →
      CongrP_m595A D Δ Γ Α (.mutBorrow (LftVar.ofOpt β) τ_f τ_p) τ (.deref :: Ps) Pt u t Α' →
      CongrP_m595A D Δ Γ Α (.resBorrow (LftVar.ofOpt α) τ_p (LftVar.ofOpt β) τ_f) τ (.loan :: Ps) Pt
        u t Α'
  /-- Merge m639: Subtype-Variants at a field of a present variant (`CongrX_m571A.variants`, the
      same field on both sides; the two-sided rebuild recorded). -/
  | variants {Α Α' : LftSet} {T : String} {τs τs' : List Ty} {V V' : List (Option (List Ty))}
      {n : Nat} {υs υs' : List Ty} {k : Nat} {σ τ u t : Ty} {Ps Pt : PathElems} :
      (Ty.variants T τs V).WellFormed D Δ →
      SubtypeTF D Δ Γ Α (.variants T τs V) (.variants T τs' V') →
      Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
      υs[k]? = some σ → υs'[k]? = some τ →
      (∀ σ' τ', SubtypeTF D Δ Γ Α σ' τ' →
        SubtypeTF D Δ Γ Α (.variants T τs (V.set n (some (υs.set k σ'))))
          (.variants T τs' (V'.set n (some (υs'.set k τ'))))) →
      CongrP_m595A D Δ Γ Α σ τ Ps Pt u t Α' →
      CongrP_m595A D Δ Γ Α (.variants T τs V) (.variants T τs' V') (.field n :: .field k :: Ps)
        (.field n :: .field k :: Pt) u t Α'

namespace CongrP_m595A

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

theorem leaf {Α Α' : LftSet} {σ τ u t : Ty} {Ps Pt : PathElems}
    (h : CongrP_m595A D Δ Γ Α σ τ Ps Pt u t Α') : SubtypeTF D Δ Γ Α' u t := by
  induction h with
  | nil h => exact h
  | box _ ih | mutBorrow _ _ _ _ ih | tuple _ _ _ _ _ ih | cons _ _ _ _ _ _ _ _ ih
  | mutLoan _ _ ih | shrLoan _ _ ih | ite0 _ _ ih | ite1 _ _ ih | resCur _ _ _ _ _ ih
  | resFut _ _ _ _ _ _ ih | resCurL _ _ _ _ _ _ ih | mutLoanDL _ _ ih | shrLoanDL _ _ ih
  | shrLoanSub _ _ _ ih | mutLoanR _ ih | shrLoanR _ ih | resBorrowR _ _ ih | resBorrowL _ _ ih
  | variants _ _ _ _ _ _ _ _ ih =>
      exact ih

theorem readS {Α Α' : LftSet} {σ τ u t : Ty} {Ps Pt : PathElems}
    (h : CongrP_m595A D Δ Γ Α σ τ Ps Pt u t Α') : Ty.AtX_m571A σ Ps u := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | mutBorrow _ _ _ _ ih => exact .mutBorrow ih
  | tuple hget _ _ _ _ ih => exact .tuple hget ih
  | cons hget _ _ _ _ _ _ _ ih => exact .cons hget ih
  | mutLoan _ _ ih => exact .mutLoan ih
  | shrLoan _ _ ih => exact .shrLoan ih
  | ite0 _ _ ih => exact .ite0 ih
  | ite1 _ _ ih => exact .ite1 ih
  | resCur _ _ _ _ _ ih => exact .resCur ih
  | resFut _ _ _ _ _ _ ih => exact .resFut ih
  | resCurL _ _ _ _ _ _ ih => exact .resCurL ih
  | mutLoanDL _ _ ih => exact .mutLoan ih
  | shrLoanDL _ _ ih => exact .shrLoan ih
  | shrLoanSub _ _ _ ih => exact .shrLoan ih
  | mutLoanR _ ih | shrLoanR _ ih | resBorrowR _ _ ih => exact ih
  | resBorrowL _ _ ih =>
      cases ih with
      | mutBorrow h => exact .resCur h
  | variants _ _ hl _ hk _ _ _ ih => exact .variants hl hk ih

theorem readT {Α Α' : LftSet} {σ τ u t : Ty} {Ps Pt : PathElems}
    (h : CongrP_m595A D Δ Γ Α σ τ Ps Pt u t Α') : Ty.AtX_m571A τ Pt t := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | mutBorrow _ _ _ _ ih => exact .mutBorrow ih
  | tuple _ hget' _ _ _ ih => exact .tuple hget' ih
  | cons _ hget' _ _ _ _ _ _ ih => exact .cons hget' ih
  | mutLoan _ _ ih => exact .mutLoan ih
  | shrLoan _ _ ih => exact .shrLoan ih
  | ite0 _ _ ih => exact .ite0 ih
  | ite1 _ _ ih => exact .ite1 ih
  | resCur _ _ _ _ _ ih => exact .resCur ih
  | resFut _ _ _ _ _ _ ih => exact .resFut ih
  | resCurL _ _ _ _ _ _ ih => exact .resCurL ih
  | mutLoanDL _ _ ih | shrLoanDL _ _ ih | shrLoanSub _ _ _ ih | resBorrowL _ _ ih => exact ih
  | mutLoanR _ ih => exact .mutLoan ih
  | shrLoanR _ ih => exact .shrLoan ih
  | resBorrowR _ _ ih =>
      cases ih with
      | mutBorrow h => exact .resCur h
  | variants _ _ _ hl' _ hk' _ _ ih => exact .variants hl' hk' ih

/-- The extended single-path decomposition is a two-path one. -/
theorem ofX {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems}
    (h : CongrX_m571A D Δ Γ Α σ τ P u t Α') : CongrP_m595A D Δ Γ Α σ τ P P u t Α' := by
  induction h with
  | nil h => exact .nil h
  | box _ ih => exact .box ih
  | mutBorrow hge hp hwf _ ih => exact .mutBorrow hge hp hwf ih
  | tuple hget hget' hlen hall _ ih => exact .tuple hget hget' hlen hall ih
  | cons hget hget' hlenτ hcomp hlen hall hwf _ ih =>
      exact .cons hget hget' hlenτ hcomp hlen hall hwf ih
  | mutLoan hle _ ih => exact .mutLoan hle ih
  | shrLoan hle _ ih => exact .shrLoan hle ih
  | ite0 h₁ _ ih => exact .ite0 h₁ ih
  | ite1 h₀ _ ih => exact .ite1 h₀ ih
  | resCur hle hge hf hwf _ ih => exact .resCur hle hge hf hwf ih
  | resFut hge hle hp hc hwf _ ih => exact .resFut hge hle hp hc hwf ih
  | resCurL hge hle hp hf hwf _ ih => exact .resCurL hge hle hp hf hwf ih
  | variants hw hs hl hl' hk hk' hreb _ ih => exact .variants hw hs hl hl' hk hk' hreb ih

/-- **The two-sided rebuild of a two-path congruent decomposition** (peels and activation
    conversions included). -/
theorem replace2 {Α Α' : LftSet} {σ τ u t : Ty} {Ps Pt : PathElems}
    (h : CongrP_m595A D Δ Γ Α σ τ Ps Pt u t Α') :
    ∀ {w' τ'}, Ty.ReplX_m571A τ Pt t w' τ' → ∀ {w σ'}, Ty.ReplX_m571A σ Ps u w σ' →
      SubtypeTF D Δ Γ Α' w w' → SubtypeTF D Δ Γ Α σ' τ' := by
  induction h with
  | nil _ =>
      intro w' τ' ht w σ' hr hw
      cases ht
      cases hr
      exact hw
  | box _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | box ht' =>
          cases hr with
          | box hr' => exact .box rfl rfl (ih ht' hr' hw)
  | @mutBorrow Α Α' α β τ_p τ'_p σ₀ τ₀ u t Ps Pt hge hp hwf _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | mutBorrow ht' =>
          cases hr with
          | mutBorrow hr' =>
              exact .mutBorrow (α := α) (β := β) (by simp only [LftVar.monadLift_eq_ofOpt])
                (by simp only [LftVar.monadLift_eq_ofOpt]) hge hp (ih ht' hr' hw) hwf
  | @tuple Α Α' τs τs' i σ₀ τ₀ u t Ps Pt hget hget' hlen hall _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | @tuple _ _ τ₁ τ₁' _ _ _ hg' ht' =>
          rw [hget'] at hg'
          cases hg'
          cases hr with
          | @tuple _ _ σ₁ σ₁' _ _ _ hg hr' =>
              rw [hget] at hg
              cases hg
              refine .tuple rfl rfl (by simpa using hlen) fun j hj => ?_
              have hj' : j < τs.length := by simpa using hj
              by_cases hji : j = i
              · subst hji
                simp only [List.getElem_set_self]
                exact ih ht' hr' hw
              · simp only [List.getElem_set_ne (Ne.symm hji)]
                exact hall j hj'
  | @cons Α Α' T n τs τs' υs υs' k σ₀ τ₀ u t Ps Pt hget hget' hlenτ hcomp hlen hall hwf _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | @cons _ _ _ _ _ τ₁ τ₁' _ _ _ hg' ht' =>
          rw [hget'] at hg'
          cases hg'
          cases hr with
          | @cons _ _ _ _ _ σ₁ σ₁' _ _ _ hg hr' =>
              rw [hget] at hg
              cases hg
              refine .cons rfl rfl hlenτ hcomp (by simpa using hlen) (fun j hj => ?_) hwf
              have hj' : j < υs.length := by simpa using hj
              by_cases hjk : j = k
              · subst hjk
                simp only [List.getElem_set_self]
                exact ih ht' hr' hw
              · simp only [List.getElem_set_ne (Ne.symm hjk)]
                exact hall j hj'
  | @mutLoan Α Α' α β σ₀ τ₀ u t Ps Pt hle _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | mutLoan ht' =>
          cases hr with
          | mutLoan hr' =>
              exact .mutLoan (α := α) (β := β) (by simp only [LftVar.monadLift_eq_ofOpt])
                (by simp only [LftVar.monadLift_eq_ofOpt]) hle (ih ht' hr' hw)
  | @shrLoan Α Α' α β σ₀ τ₀ u t Ps Pt hle _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | @shrLoan _ _ τ₁' _ _ _ ht' =>
          cases hr with
          | @shrLoan _ _ σ₁' _ _ _ hr' =>
              exact .shrLoan (α := α) (β := β) (τ := σ₁') (τ' := τ₁')
                (by simp only [LftVar.monadLift_eq_ofOpt])
                (by simp only [LftVar.monadLift_eq_ofOpt]) hle (by
                  simpa only [LftVar.monadLift_eq_ofOpt] using ih ht' hr' hw)
  | ite0 h₁ _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | ite0 ht' =>
          cases hr with
          | ite0 hr' => exact .ifThenElse rfl rfl (ih ht' hr' hw) h₁
  | ite1 h₀ _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | ite1 ht' =>
          cases hr with
          | ite1 hr' => exact .ifThenElse rfl rfl h₀ (ih ht' hr' hw)
  | @resCur Α Α' α α' β β' τ_p τ'_p τ_f τ'_f u t Ps Pt hle hge hf hwf _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | resCur ht' =>
          cases hr with
          | resCur hr' =>
              exact .resBorrow (α := α) (α' := α') (β := β) (β' := β')
                (by simp only [LftVar.monadLift_eq_ofOpt]) (by simp only [LftVar.monadLift_eq_ofOpt])
                hle hge (ih ht' hr' hw) hf hwf
  | @resFut Α Α' α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f u t Ps Pt hge hle hp hc hwf _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | resFut ht' =>
          cases hr with
          | resFut hr' =>
              exact .resLoan (α := α) (α' := α') (β := β) (β' := β')
                (by simp only [LftVar.monadLift_eq_ofOpt]) (by simp only [LftVar.monadLift_eq_ofOpt])
                hge hle hp hc (ih ht' hr' hw) hwf
  | @resCurL Α Α' α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f u t Ps Pt hge hle hp hf hwf _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | resCurL ht' =>
          cases hr with
          | resCurL hr' =>
              exact .resLoan (α := α) (α' := α') (β := β) (β' := β')
                (by simp only [LftVar.monadLift_eq_ofOpt]) (by simp only [LftVar.monadLift_eq_ofOpt])
                hge hle hp (ih ht' hr' hw) hf hwf
  | @mutLoanDL Α Α' α σ₀ τ₀ u t Ps Pt hd _ ih =>
      intro w' τ' ht w σ' hr hw
      cases hr with
      | mutLoan hr' =>
          exact .mutLoanDeadLeft (α := α) (by simp only [LftVar.monadLift_eq_ofOpt]) rfl hd
            (ih ht hr' hw)
  | @shrLoanDL Α Α' α σ₀ τ₀ u t Ps Pt hd _ ih =>
      intro w' τ' ht w σ' hr hw
      cases hr with
      | shrLoan hr' =>
          exact .shrLoanDeadLeft (α := α) (by simp only [LftVar.monadLift_eq_ofOpt]) rfl hd
            (ih ht hr' hw)
  | @shrLoanSub Α Α' α β σ₀ τ₀ u t Ps Pt hβ hle _ ih =>
      intro w' τ' ht w σ' hr hw
      cases hr with
      | shrLoan hr' =>
          exact .shrLoanSubsumed (α := α) (β := β) (by simp only [LftVar.monadLift_eq_ofOpt]) rfl
            hβ hle (ih ht hr' hw)
  | @mutLoanR Α Α' α σ₀ τ₀ u t Ps Pt _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | mutLoan ht' =>
          exact .mutLoanRight (α := α) rfl (by simp only [LftVar.monadLift_eq_ofOpt])
            (ih ht' hr hw)
  | @shrLoanR Α Α' α σ₀ τ₀ u t Ps Pt _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | shrLoan ht' =>
          exact .shrLoanRight (α := α) rfl (by simp only [LftVar.monadLift_eq_ofOpt])
            (ih ht' hr hw)
  | @resBorrowR Α Α' α β σ₀ τ_p τ_f u t Ps Pt _ hwf ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | @resCur _ _ _ τ_p' _ _ _ _ ht' =>
          exact .resBorrowRight (α := α) (β := β) (τ_p := τ_p') (τ_f := τ_f) (by simp only [LftVar.monadLift_eq_ofOpt])
            (by simpa only [LftVar.monadLift_eq_ofOpt] using ih (.mutBorrow ht') hr hw) hwf
  | @resBorrowL Α Α' α β τ₀ τ_p τ_f u t Ps Pt hd _ ih =>
      intro w' τ' ht w σ' hr hw
      cases hr with
      | @resCur _ _ _ τ_p' _ _ _ _ hr' =>
          exact .resBorrowLeft (α := α) (β := β) (τ_p := τ_p') (τ_f := τ_f) (by simp only [LftVar.monadLift_eq_ofOpt]) hd
            (by simpa only [LftVar.monadLift_eq_ofOpt] using ih ht (.mutBorrow hr') hw)
  | variants _ _ hl hl' hk hk' hreb _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | variants hg' hgk' ht' =>
          rw [hl'] at hg'
          cases hg'
          rw [hk'] at hgk'
          cases hgk'
          cases hr with
          | variants hg hgk hr' =>
              rw [hl] at hg
              cases hg
              rw [hk] at hgk
              cases hgk
              exact hreb _ _ (ih ht' hr' hw)

end CongrP_m595A

/-! ### Multi-hop locations (E-MULTIHOP) -/

/-- Proof-only (round m595A): **a list of fold hops** — each `(T, j, Pa)`: into the type argument `j`
    of the ADT `T` read at the current location, then the extended path `Pa` inside it. -/
abbrev Hops_m595A := List (String × Nat × PathElems)

/-- Every hop of the list is covariant and non-call. -/
def CovHs_m595A (D : DeclCtx) (hs : Hops_m595A) : Prop := ∀ h ∈ hs, CovH_m585 D (some h)

/-- Proof-only (round m595A): **a multi-hop location of a type**: an extended path, then a list of
    fold hops (nested folds at the outer fold's parameter position). -/
inductive Ty.AtLs_m595A : Ty → PathElems → Hops_m595A → Ty → Prop
  | x {σ u : Ty} {P : PathElems} : Ty.AtX_m571A σ P u → Ty.AtLs_m595A σ P [] u
  | hop {σ u τ : Ty} {P Pa : PathElems} {hs : Hops_m595A} {T : String}
      {αs : List (Option LftVar)} {τs : List Ty} {j : Nat} :
      Ty.AtX_m571A σ P (.adt T αs τs) → τs[j]? = some τ → Ty.AtLs_m595A τ Pa hs u →
      Ty.AtLs_m595A σ P ((T, j, Pa) :: hs) u

/-- Proof-only (round m595A): **a one-node replacement at a multi-hop location**. -/
inductive Ty.ReplLs_m595A : Ty → PathElems → Hops_m595A → Ty → Ty → Ty → Prop
  | x {σ u w σ' : Ty} {P : PathElems} : Ty.ReplX_m571A σ P u w σ' → Ty.ReplLs_m595A σ P [] u w σ'
  | hop {σ u w σ' τ τ' : Ty} {P Pa : PathElems} {hs : Hops_m595A} {T : String}
      {αs : List (Option LftVar)} {τs : List Ty} {j : Nat} :
      τs[j]? = some τ → Ty.ReplLs_m595A τ Pa hs u w τ' →
      Ty.ReplX_m571A σ P (.adt T αs τs) (.adt T αs (τs.set j τ')) σ' →
      Ty.ReplLs_m595A σ P ((T, j, Pa) :: hs) u w σ'

/-- Setting a list entry to its own value. -/
theorem listSetSelf_m595A {α : Type} {l : List α} {j : Nat} {a : α} (h : l[j]? = some a) :
    l.set j a = l := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
  simp

/-- The identity replacement along an extended path. -/
theorem Ty.AtX_m571A.replSelf_m595A {σ u : Ty} {P : PathElems} (h : Ty.AtX_m571A σ P u) :
    Ty.ReplX_m571A σ P u u σ := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih =>
      have h' := Ty.ReplX_m571A.tuple hget ih
      rwa [listSetSelf_m595A hget] at h'
  | @cons T n τs υs k υ u P hget _ ih =>
      have h' := Ty.ReplX_m571A.cons (T := T) (n := n) (τs := τs) hget ih
      rwa [listSetSelf_m595A hget] at h'
  | mutBorrow _ ih => exact .mutBorrow ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | ite0 _ ih => exact .ite0 ih
  | ite1 _ ih => exact .ite1 ih
  | resCur _ ih => exact .resCur ih
  | resFut _ ih => exact .resFut ih
  | resCurL _ ih => exact .resCurL ih
  | @variants T τs V n υs k υ u P hl hget _ ih =>
      have hVn : V[n]? = some (some υs) := by
        unfold Variants.lookup at hl
        cases hv : V[n]? with
        | none => rw [hv] at hl; cases hl
        | some x => rw [hv] at hl; cases x with
          | none => cases hl
          | some ws => cases hl; rfl
      have h' := Ty.ReplX_m571A.variants (T := T) (τs := τs) hl hget ih
      rwa [listSetSelf_m595A hget, listSetSelf_m595A hVn] at h'

namespace Ty.AtLs_m595A

/-- The identity replacement at a multi-hop location. -/
theorem replSelf {σ u : Ty} {P : PathElems} {hs : Hops_m595A} (h : Ty.AtLs_m595A σ P hs u) :
    Ty.ReplLs_m595A σ P hs u u σ := by
  induction h with
  | x h => exact .x h.replSelf_m595A
  | @hop σ u τ P Pa hs T αs τs j hA hj _ ih =>
      have h' : Ty.ReplX_m571A σ P (.adt T αs τs) (.adt T αs (τs.set j τ)) σ := by
        rw [listSetSelf_m595A hj]
        exact hA.replSelf_m595A
      exact .hop hj ih h'

/-- Every node at a multi-hop location can be replaced. -/
theorem replace_exists {σ u : Ty} {P : PathElems} {hs : Hops_m595A}
    (h : Ty.AtLs_m595A σ P hs u) (w : Ty) : ∃ σ', Ty.ReplLs_m595A σ P hs u w σ' := by
  induction h with
  | x h =>
      obtain ⟨σ', h'⟩ := h.replace_exists w
      exact ⟨σ', .x h'⟩
  | @hop σ u τ P Pa hs T αs τs j hA hj _ ih =>
      obtain ⟨τ', h'⟩ := ih
      obtain ⟨σ', h''⟩ := hA.replace_exists (.adt T αs (τs.set j τ'))
      exact ⟨σ', .hop hj h' h''⟩

/-- Well-formedness descends to a multi-hop location. -/
theorem wellFormed {D : DeclCtx} {Δ : TyVarCtx} {σ u : Ty} {P : PathElems} {hs : Hops_m595A}
    (h : Ty.AtLs_m595A σ P hs u) (hw : σ.WellFormed D Δ) : u.WellFormed D Δ := by
  induction h with
  | x h => exact h.wellFormed hw
  | hop hA hj _ ih =>
      exact ih ((Ty.WellFormed.adt_iff.mp (hA.wellFormed hw)).2.1 _ (List.mem_of_getElem? hj))

end Ty.AtLs_m595A

namespace Ty.ReplLs_m595A

/-- A replacement at a multi-hop location reads the replaced node. -/
theorem read {σ u w σ' : Ty} {P : PathElems} {hs : Hops_m595A}
    (h : Ty.ReplLs_m595A σ P hs u w σ') : Ty.AtLs_m595A σ P hs u := by
  induction h with
  | x h => exact .x h.read
  | hop hj _ hout ih => exact .hop hout.read hj ih

/-- Well-formedness and compatibility of a replacement at a multi-hop location. -/
theorem wf {D : DeclCtx} {Δ : TyVarCtx} {σ u w σ' : Ty} {P : PathElems} {hs : Hops_m595A}
    (h : Ty.ReplLs_m595A σ P hs u w σ') (hσ : σ.WellFormed D Δ) (hw : w.WellFormed D Δ)
    (hc : Compat D u w) : σ'.WellFormed D Δ ∧ Compat D σ σ' := by
  induction h with
  | x h => exact h.wf hσ hw hc
  | hop hj _ hout ih =>
      have hA := hout.read.wellFormed hσ
      have hτ := (Ty.WellFormed.adt_iff.mp hA).2.1 _ (List.mem_of_getElem? hj)
      obtain ⟨h1, h2⟩ := ih hτ hw hc
      obtain ⟨h3, h4⟩ := Ty.adtSet_wf_m585 hj hA h1 h2
      exact hout.wf hσ h3 h4

/-- Validity of a replacement at a multi-hop location. -/
theorem validLifetimes {Γ : LftCtx} {σ u w σ' : Ty} {P : PathElems} {hs : Hops_m595A}
    (h : Ty.ReplLs_m595A σ P hs u w σ') (hσ : σ.ValidLifetimes Γ) (hw : w.ValidLifetimes Γ) :
    σ'.ValidLifetimes Γ := by
  induction h with
  | x h => exact h.validLifetimes hσ hw
  | hop hj _ hout ih =>
      have hA := hout.read.allValid hσ
      have hτ := (Ty.ValidLifetimes_adt.mp hA).2 _ (List.mem_of_getElem? hj)
      exact hout.validLifetimes hσ (Ty.adtSet_valid_m585 hA (ih hτ hw))

/-- **A one-node replacement at a covariant multi-hop location whose node step holds at every
    index is a supertype at every index** (`BC.Ty.ReplX_m571A.subAny`, then Subtype-Adt at each hop,
    innermost first). -/
theorem subAny {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {σ u w σ' : Ty} {P : PathElems}
    {hs : Hops_m595A} (h : Ty.ReplLs_m595A σ P hs u w σ') (hσ : σ.WellFormed D Δ)
    (hcov : CovHs_m595A D hs) (hw : w.WellFormed D Δ) (hc : Compat D u w)
    (hu : ∀ Α, SubtypeTF D Δ Γ Α u w) : ∀ Α, SubtypeTF D Δ Γ Α σ σ' := by
  induction h with
  | x h => exact h.subAny hσ hu
  | @hop σ u w σ' τ τ' P Pa hs T αs τs j hj hin hout ih =>
      have hA := hout.read.wellFormed hσ
      obtain ⟨⟨T_d, hT, -, -⟩, hτs, hcl⟩ := Ty.WellFormed.adt_iff.mp hA
      have hτ : τ.WellFormed D Δ := hτs _ (List.mem_of_getElem? hj)
      obtain ⟨hτ', -⟩ := hin.wf hτ hw hc
      obtain ⟨hc1, hc2⟩ := hcov (T, j, Pa) List.mem_cons_self T_d hT
      have hin' := ih hτ (fun h hh => hcov h (List.mem_cons_of_mem _ hh)) hw hc hu
      obtain ⟨αs', rfl⟩ := listOfOpt_m585 hcl
      exact hout.subAny hσ fun Α =>
        SubtypeTF.adtArgStep_m585 hT hj hc1 hc2 (hin' ∅) hτs hτ'

/-- A replacement inside the node replaced along an extended path. -/
theorem append {σ n n' u w σ' : Ty} {P Q : PathElems} {hs : Hops_m595A}
    (h : Ty.ReplX_m571A σ P n n' σ') (h' : Ty.ReplLs_m595A n Q hs u w n') :
    Ty.ReplLs_m595A σ (P ++ Q) hs u w σ' := by
  cases h' with
  | x h' => exact .x (h.append_m585 h')
  | hop hj hin hout => exact .hop hj hin (h.append_m585 hout)

/-- A single-hop replacement (`BC.Ty.ReplL_m585`) is a multi-hop one. -/
theorem ofL {σ u w σ' : Ty} {P : PathElems} {hop : Hop_m585}
    (h : Ty.ReplL_m585 σ P hop u w σ') : Ty.ReplLs_m595A σ P hop.toList u w σ' := by
  cases h with
  | x h => exact .x h
  | hop hj hin hout => exact .hop hj (.x hin) hout

end Ty.ReplLs_m595A

/-- The covariance of a single hop is that of its one-element list. -/
theorem CovH_m585.toHs_m595A {D : DeclCtx} {hop : Hop_m585} (h : CovH_m585 D hop) :
    CovHs_m595A D hop.toList := by
  intro x hx
  cases hop with
  | none => simp at hx
  | some y =>
      simp only [Option.toList_some, List.mem_singleton] at hx
      subst hx
      exact h

/-- Proof-only (round m595A): **a two-path congruent decomposition down to multi-hop locations**
    (E-MULTIHOP over E-PEEL): the two-path decomposition (`BC.CongrP_m595A`) down to an ADT pair, then
    Subtype-Adt at a covariant non-call argument `j`, decomposed at `∅` again — any number of times.
    The source / target locations are `(Ps, hsS)` / `(Pt, hsT)` (same ADTs and arguments). -/
inductive CongrLs_m595A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    LftSet → Ty → Ty → PathElems → PathElems → Hops_m595A → Hops_m595A → Ty → Ty → LftSet → Prop
  | x {Α Α' : LftSet} {σ τ u t : Ty} {Ps Pt : PathElems} :
      CongrP_m595A D Δ Γ Α σ τ Ps Pt u t Α' → CongrLs_m595A D Δ Γ Α σ τ Ps Pt [] [] u t Α'
  | hop {Α Α' Α₁ : LftSet} {σ τ u t : Ty} {Ps Pt Pas Pat : PathElems} {hsS hsT : Hops_m595A}
      {T : String} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty} {j : Nat}
      {σj τj : Ty} :
      D.HasTypeDecl T T_d → τs[j]? = some σj → τs'[j]? = some τj →
      T_d.tyVarVariance j = .covariant → T_d.varIsCall j = false →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ k (hk : k < τs.length), SubtypeVTF D Δ Γ (T_d.tyVarVariance k) τs[k] τs'[k]) →
      (∀ k (hk : k < τs.length), T_d.varIsCall k = true →
        SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance k) τs[k] τs'[k]) →
      (∀ k (hk : k < τs'.length), Ty.WellFormed D Δ τs'[k]) →
      (∀ k (hk : k < τs.length), Ty.WellFormed D Δ τs[k]) →
      CongrP_m595A D Δ Γ Α σ τ Ps Pt (.adt T (αs.map LftVar.ofOpt) τs)
        (.adt T (αs'.map LftVar.ofOpt) τs') Α₁ →
      CongrLs_m595A D Δ Γ ∅ σj τj Pas Pat hsS hsT u t Α' →
      CongrLs_m595A D Δ Γ Α σ τ Ps Pt ((T, j, Pas) :: hsS) ((T, j, Pat) :: hsT) u t Α'

namespace CongrLs_m595A

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- The leaf of a multi-hop decomposition. -/
theorem leaf {Α Α' : LftSet} {σ τ u t : Ty} {Ps Pt : PathElems} {hsS hsT : Hops_m595A}
    (h : CongrLs_m595A D Δ Γ Α σ τ Ps Pt hsS hsT u t Α') : SubtypeTF D Δ Γ Α' u t := by
  induction h with
  | x h => exact h.leaf
  | hop _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- The covariance of the hops of a multi-hop decomposition (source side). -/
theorem covHsS {Α Α' : LftSet} {σ τ u t : Ty} {Ps Pt : PathElems} {hsS hsT : Hops_m595A}
    (h : CongrLs_m595A D Δ Γ Α σ τ Ps Pt hsS hsT u t Α') : CovHs_m595A D hsS := by
  induction h with
  | x _ => intro x hx; simp at hx
  | hop hT _ _ hcov hnc _ _ _ _ _ _ _ _ _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · intro T_d' hT'
        cases hT.unique hT'
        exact ⟨hcov, hnc⟩
      · exact ih x hx

/-- The covariance of the hops of a multi-hop decomposition (target side). -/
theorem covHsT {Α Α' : LftSet} {σ τ u t : Ty} {Ps Pt : PathElems} {hsS hsT : Hops_m595A}
    (h : CongrLs_m595A D Δ Γ Α σ τ Ps Pt hsS hsT u t Α') : CovHs_m595A D hsT := by
  induction h with
  | x _ => intro x hx; simp at hx
  | hop hT _ _ hcov hnc _ _ _ _ _ _ _ _ _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · intro T_d' hT'
        cases hT.unique hT'
        exact ⟨hcov, hnc⟩
      · exact ih x hx

/-- A two-path decomposition is a hop-free multi-hop one. -/
theorem ofP {Α Α' : LftSet} {σ τ u t : Ty} {Ps Pt : PathElems}
    (h : CongrP_m595A D Δ Γ Α σ τ Ps Pt u t Α') : CongrLs_m595A D Δ Γ Α σ τ Ps Pt [] [] u t Α' :=
  .x h

/-- A single-hop decomposition (`BC.CongrL_m585`) is a multi-hop one. -/
theorem ofL {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems} {hop : Hop_m585}
    (h : CongrL_m585 D Δ Γ Α σ τ P hop u t Α') :
    CongrLs_m595A D Δ Γ Α σ τ P P hop.toList hop.toList u t Α' := by
  cases h with
  | x h => exact .x (.ofX h)
  | hop hT hgs hgt hcov hnc hlenα hlft hlenτ hargs hcall hwτ' hwτ hout hin =>
      exact .hop hT hgs hgt hcov hnc hlenα hlft hlenτ hargs hcall hwτ' hwτ (.ofX hout)
        (.x (.ofX hin))

/-- **The two-sided rebuild of a multi-hop decomposition** (both replaced nodes well formed and
    compatible with the leaves they replace). -/
theorem replace2 {Α Α' : LftSet} {σ τ u t : Ty} {Ps Pt : PathElems} {hsS hsT : Hops_m595A}
    (h : CongrLs_m595A D Δ Γ Α σ τ Ps Pt hsS hsT u t Α') {w w' : Ty}
    (hww : w.WellFormed D Δ) (hww' : w'.WellFormed D Δ) (hcu : Compat D u w)
    (hct : Compat D t w') (hw : SubtypeTF D Δ Γ Α' w w') :
    ∀ {τ'}, Ty.ReplLs_m595A τ Pt hsT t w' τ' → ∀ {σ'}, Ty.ReplLs_m595A σ Ps hsS u w σ' →
      SubtypeTF D Δ Γ Α σ' τ' := by
  induction h with
  | x h =>
      intro τ' ht σ' hr
      cases ht with
      | x ht =>
          cases hr with
          | x hr => exact h.replace2 ht hr hw
  | @hop Α Α' Α₁ σ τ u t Ps Pt Pas Pat hsS hsT T T_d αs αs' τs τs' j σj τj hT hgs hgt hcov hnc
      hlenα hlft hlenτ hargs hcall hwτ' hwτ hout _ ih =>
      intro τ'' ht σ'' hr
      cases ht with
      | @hop _ _ _ _ τ₁ τ₁' _ _ _ _ αsT τsT _ hg' hin' hout' =>
          obtain ⟨-, hαT, hτT⟩ := Ty.adt.inj (hout.readT.det_m585 hout'.read).symm
          subst αsT τsT
          rw [hgt] at hg'
          cases hg'
          cases hr with
          | @hop _ _ _ _ σ₁ σ₁' _ _ _ _ αsS τsS _ hg hin'' hout'' =>
              obtain ⟨-, hαS, hτS⟩ := Ty.adt.inj (hout.readS.det_m585 hout''.read).symm
              subst αsS τsS
              rw [hgs] at hg
              cases hg
              obtain ⟨hjs, hσjEq⟩ := List.getElem?_eq_some_iff.mp hgs
              obtain ⟨hjt, hτjEq⟩ := List.getElem?_eq_some_iff.mp hgt
              have hσjwf : σj.WellFormed D Δ := hσjEq ▸ hwτ j hjs
              have hτjwf : τj.WellFormed D Δ := hτjEq ▸ hwτ' j hjt
              obtain ⟨hσ₁wf, -⟩ := hin''.wf hσjwf hww hcu
              obtain ⟨hτ₁wf, -⟩ := hin'.wf hτjwf hww' hct
              have hsub := ih hcu hct hw hin' hin''
              refine hout.replace2 hout' hout'' (.adt (αs := αs) (αs' := αs')
                (τs := τs.set j σ₁') (τs' := τs'.set j τ₁') rfl rfl hT hlenα hlft
                (by simp [hlenτ]) (fun k hk => ?_) (fun k hk hk' => ?_) (fun k hk => ?_)
                (fun k hk => ?_))
              · have hk' : k < τs.length := by simpa using hk
                by_cases hkj : j = k
                · subst hkj
                  simp only [List.getElem_set_self]
                  rw [hcov]
                  exact .covariant hsub
                · simp only [List.getElem_set_ne hkj]
                  exact hargs k hk'
              · have hk2 : k < τs.length := by simpa using hk
                by_cases hkj : j = k
                · subst hkj
                  rw [hnc] at hk'
                  exact absurd hk' (by decide)
                · simp only [List.getElem_set_ne hkj]
                  exact hcall k hk2 hk'
              · by_cases hkj : j = k
                · subst hkj
                  simp only [List.getElem_set_self]
                  exact hτ₁wf
                · simp only [List.getElem_set_ne hkj]
                  exact hwτ' k (by simpa using hk)
              · by_cases hkj : j = k
                · subst hkj
                  simp only [List.getElem_set_self]
                  exact hσ₁wf
                · simp only [List.getElem_set_ne hkj]
                  exact hwτ k (by simpa using hk)

/-- The source of a multi-hop decomposition reads its leaf. -/
theorem readS {Α Α' : LftSet} {σ τ u t : Ty} {Ps Pt : PathElems} {hsS hsT : Hops_m595A}
    (h : CongrLs_m595A D Δ Γ Α σ τ Ps Pt hsS hsT u t Α') : Ty.AtLs_m595A σ Ps hsS u := by
  induction h with
  | x h => exact .x h.readS
  | hop _ hgs _ _ _ _ _ _ _ _ _ _ hout _ ih => exact .hop hout.readS hgs ih

/-- The target of a multi-hop decomposition reads its leaf. -/
theorem readT {Α Α' : LftSet} {σ τ u t : Ty} {Ps Pt : PathElems} {hsS hsT : Hops_m595A}
    (h : CongrLs_m595A D Δ Γ Α σ τ Ps Pt hsS hsT u t Α') : Ty.AtLs_m595A τ Pt hsT t := by
  induction h with
  | x h => exact .x h.readT
  | hop _ _ hgt _ _ _ _ _ _ _ _ _ hout _ ih => exact .hop hout.readT hgt ih

/-- Transport along an equation of the source path. -/
theorem castPs {Α Α' : LftSet} {σ τ u t : Ty} {Ps Ps' Pt : PathElems} {hsS hsT : Hops_m595A}
    (h : CongrLs_m595A D Δ Γ Α σ τ Ps Pt hsS hsT u t Α') (e : Ps = Ps') :
    CongrLs_m595A D Δ Γ Α σ τ Ps' Pt hsS hsT u t Α' := e ▸ h

/-- **The one-sided rebuild** (target unchanged): the source's leaf replaced by `w ≤ t`. -/
theorem replaceS {Α Α' : LftSet} {σ τ u t : Ty} {Ps Pt : PathElems} {hsS hsT : Hops_m595A}
    (h : CongrLs_m595A D Δ Γ Α σ τ Ps Pt hsS hsT u t Α') {w : Ty} (hww : w.WellFormed D Δ)
    (hwt : t.WellFormed D Δ) (hcu : Compat D u w) (hw : SubtypeTF D Δ Γ Α' w t) {σ' : Ty}
    (hr : Ty.ReplLs_m595A σ Ps hsS u w σ') : SubtypeTF D Δ Γ Α σ' τ :=
  h.replace2 hww hwt hcu .refl hw h.readT.replSelf hr

end CongrLs_m595A

/-! ### Call parameters (E-CALL): the `fnptr`-mode side -/

/-- Proof-only (merge m639): **a well-formed set of variants is below itself, in any core mode, with
    a field of a present variant replaced by a supertype** (Subtype-Variants; the declaration facts
    from the well-formedness of the set). -/
theorem SubtypeM.variants_setTgt_m585V {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {T : String} {τs : List Ty} {V : List (Option (List Ty))} {n k : Nat}
    {υs : List Ty} {υ' : Ty} (hwf : (Ty.variants T τs V).WellFormed D Δ)
    (hl : Variants.lookup V n = some υs) (hk : k < υs.length) (h : SubtypeM D Δ Γ Α m υs[k] υ') :
    SubtypeM D Δ Γ Α m (.variants T τs V) (.variants T τs (V.set n (some (υs.set k υ')))) := by
  have hnV : n < V.length := Variants.lt_length_of_lookup hl
  obtain ⟨-, ⟨T_d, hd, hτlen, hVlen, -, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hwf.toL
  have hnone : ∀ i, Variants.lookup V i ≠ none →
      Variants.lookup (V.set n (some (υs.set k υ'))) i ≠ none := by
    intro i hi
    by_cases hin : i = n
    · subst hin
      rw [Variants.lookup_set_self hnV]
      exact Option.some_ne_none _
    · rw [Variants.lookup_set_ne hin]
      exact hi
  have hlen : ∀ i ws ws', Variants.lookup V i = some ws ∧
      Variants.lookup (V.set n (some (υs.set k υ'))) i = some ws' → ws.length = ws'.length := by
    rintro i ws ws' ⟨h1, h2⟩
    by_cases hin : i = n
    · subst hin
      rw [hl, Option.some.injEq] at h1
      rw [Variants.lookup_set_self hnV, Option.some.injEq] at h2
      subst h1 h2
      simp
    · rw [Variants.lookup_set_ne hin, h1, Option.some.injEq] at h2
      subst h2
      rfl
  have hall : ∀ i ws ws', Variants.lookup V i = some ws ∧
      Variants.lookup (V.set n (some (υs.set k υ'))) i = some ws' →
        ∀ j (hj : j < ws.length) (hj' : j < ws'.length), SubtypeM D Δ Γ Α m ws[j] ws'[j] := by
    rintro i ws ws' ⟨h1, h2⟩ j hj hj'
    by_cases hin : i = n
    · subst hin
      rw [hl, Option.some.injEq] at h1
      rw [Variants.lookup_set_self hnV, Option.some.injEq] at h2
      subst h1 h2
      by_cases hjk : j = k
      · subst hjk
        simp only [List.getElem_set_self]
        exact h
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        exact .refl
    · rw [Variants.lookup_set_ne hin, h1, Option.some.injEq] at h2
      subst h2
      exact .refl
  have hvac : ∀ i ws', ¬ (Variants.lookup V i = none ∧
      Variants.lookup (V.set n (some (υs.set k υ'))) i = some ws') := by
    rintro i ws' ⟨h1, h2⟩
    by_cases hin : i = n
    · subst hin
      rw [hl] at h1
      cases h1
    · rw [Variants.lookup_set_ne hin, h1] at h2
      cases h2
  exact .variants rfl rfl hd rfl hτlen.symm (fun _ _ => .refl) (by simp)
    (by rw [List.length_set]; exact hVlen.symm) hnone hlen hall rfl
    (fun i ws' hi => absurd hi (hvac i ws')) (fun i ws' hi => absurd hi (hvac i ws'))

/-- **A one-node replacement whose node step holds at every index in a mode `m` is a supertype at
    every index in `m`** (core `SubtypeM`; the congruence rules used carry no mode guard, so `m` may
    be `fnptr` — the mode of a `Call` parameter). -/
theorem Ty.ReplX_m571A.subAnyM_m595A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode} :
    ∀ {σ : Ty} {P : PathElems} {u w σ' : Ty}, Ty.ReplX_m571A σ P u w σ' →
      σ.WellFormed D Δ → (∀ Α, SubtypeM D Δ Γ Α m u w) → ∀ Α, SubtypeM D Δ Γ Α m σ σ' := by
  intro σ P u w σ' h
  induction h with
  | nil => exact fun _ hu => hu
  | box _ ih =>
      intro hσ hu Α
      exact .box rfl rfl (ih (Ty.WellFormed.box_iff.mp hσ) hu Α)
  | @tuple τs i τ τ' u w P hget _ ih =>
      intro hσ hu Α
      have hall := Ty.WellFormed.tuple_iff.mp hσ
      obtain ⟨hi, hτ⟩ := List.getElem?_eq_some_iff.mp hget
      refine .tuple rfl rfl (by simp) fun j hj => ?_
      by_cases hij : i = j
      · subst hij
        simp only [List.getElem_set_self]
        rw [hτ]
        exact ih (hall _ (List.mem_of_getElem? hget)) hu Α
      · rw [List.getElem_set_ne hij]
        exact .refl
  | @cons T n τs υs k υ υ' u w P hget _ ih =>
      intro hσ hu Α
      obtain ⟨-, -, hυs⟩ := Ty.WellFormed.cons_iff.mp hσ
      obtain ⟨hk, hυ⟩ := List.getElem?_eq_some_iff.mp hget
      refine .cons rfl rfl rfl (fun _ _ => .refl) (by simp) (fun j hj => ?_)
      by_cases hkj : k = j
      · subst hkj
        simp only [List.getElem_set_self]
        rw [hυ]
        exact ih (hυs _ (List.mem_of_getElem? hget)) hu Α
      · rw [List.getElem_set_ne hkj]
        exact .refl
  | @mutBorrow α τ_p τ_c τ'_c u w P _ ih =>
      intro hσ hu Α
      obtain ⟨-, -, hc, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hσ
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hcl
      exact .mutBorrow (α := α') (β := α') (τ_p := τ_p) (τ'_p := τ_p)
        (by simp only [LftVar.monadLift_eq_ofOpt])
        (by simp only [LftVar.monadLift_eq_ofOpt]) .refl .refl (ih hc hu _)
  | @mutLoan α τ τ' u w P _ ih =>
      intro hσ hu Α
      obtain ⟨hτ, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hσ
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hcl
      exact .mutLoan (α := α') (β := α') (by simp only [LftVar.monadLift_eq_ofOpt])
        (by simp only [LftVar.monadLift_eq_ofOpt]) .refl (ih hτ hu Α)
  | @shrLoan α τ τ' u w P _ ih =>
      intro hσ hu Α
      obtain ⟨hτ, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hσ
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hcl
      exact .shrLoan (α := α') (β := α') (by simp only [LftVar.monadLift_eq_ofOpt])
        (by simp only [LftVar.monadLift_eq_ofOpt]) .refl (ih hτ hu _)
  | ite0 _ ih =>
      intro hσ hu Α
      obtain ⟨-, h0, -⟩ := Ty.WellFormed.ifThenElse_iff.mp hσ
      exact .ifThenElse rfl rfl (ih h0 hu Α) .refl
  | ite1 _ ih =>
      intro hσ hu Α
      obtain ⟨-, -, h1⟩ := Ty.WellFormed.ifThenElse_iff.mp hσ
      exact .ifThenElse rfl rfl .refl (ih h1 hu Α)
  | @resCur α β τ_p τ'_p τ_f u w P _ ih =>
      intro hσ hu Α
      obtain ⟨-, hp, -, hcl₁, hcl₂⟩ := Ty.WellFormed.resBorrow_iff.mp hσ
      obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists hcl₁
      obtain ⟨b', rfl⟩ := LftVar.LC_nil_exists hcl₂
      exact .resBorrow (α := a') (α' := a') (β := b') (β' := b') (τ_f := τ_f) (τ'_f := τ_f)
        (by simp only [LftVar.monadLift_eq_ofOpt]) (by simp only [LftVar.monadLift_eq_ofOpt])
        .refl .refl (ih hp hu _) .refl
  | @resFut α β τ_p τ_c τ_f τ'_f u w P _ ih =>
      intro hσ hu Α
      obtain ⟨-, -, -, -, hf, hcl₁, hcl₂⟩ := Ty.WellFormed.resLoan_iff.mp hσ
      obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists hcl₁
      obtain ⟨b', rfl⟩ := LftVar.LC_nil_exists hcl₂
      exact .resLoan (α := a') (α' := a') (β := b') (β' := b') (τ_p := τ_p) (τ'_p := τ_p)
        (τ_c := τ_c) (τ'_c := τ_c)
        (by simp only [LftVar.monadLift_eq_ofOpt]) (by simp only [LftVar.monadLift_eq_ofOpt])
        .refl .refl .refl .refl (ih hf hu Α)
  | @resCurL α β τ_p τ_c τ'_c τ_f u w P _ ih =>
      intro hσ hu Α
      obtain ⟨-, -, -, hc, -, hcl₁, hcl₂⟩ := Ty.WellFormed.resLoan_iff.mp hσ
      obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists hcl₁
      obtain ⟨b', rfl⟩ := LftVar.LC_nil_exists hcl₂
      exact .resLoan (α := a') (α' := a') (β := b') (β' := b') (τ_p := τ_p) (τ'_p := τ_p)
        (τ_f := τ_f) (τ'_f := τ_f)
        (by simp only [LftVar.monadLift_eq_ofOpt]) (by simp only [LftVar.monadLift_eq_ofOpt])
        .refl .refl .refl (ih hc hu _) .refl
  | variants hl hget _ ih =>
      intro hσ hu Α
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact SubtypeM.variants_setTgt_m585V hσ hl hk
        (ih ((Ty.WellFormed.variants_inv hσ).2 _ _ hl _ hk) hu Α)

/-- Every hop of the list enters a covariant argument (call parameters allowed). -/
def CovHsV_m595A (D : DeclCtx) (hs : Hops_m595A) : Prop :=
  ∀ h ∈ hs, ∀ T_d, D.HasTypeDecl h.1 T_d → T_d.tyVarVariance h.2.1 = .covariant

/-- Non-call covariance is covariance. -/
theorem CovHs_m595A.toV {D : DeclCtx} {hs : Hops_m595A} (h : CovHs_m595A D hs) :
    CovHsV_m595A D hs := fun x hx T_d hT => (h x hx T_d hT).1

/-- **A replacement at a covariant multi-hop location whose node step holds in EVERY mode at every
    index is a supertype in every mode at every index** (core Subtype-Adt at each hop: the argument's
    mode `adt_mode` may be `fnptr`). -/
theorem Ty.ReplLs_m595A.subAnyM {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {σ u w σ' : Ty}
    {P : PathElems} {hs : Hops_m595A} (h : Ty.ReplLs_m595A σ P hs u w σ')
    (hσ : σ.WellFormed D Δ) (hcov : CovHsV_m595A D hs) (hw : w.WellFormed D Δ) (hc : Compat D u w)
    (hu : ∀ m Α, SubtypeM D Δ Γ Α m u w) : ∀ m Α, SubtypeM D Δ Γ Α m σ σ' := by
  induction h with
  | x h => exact fun m => h.subAnyM_m595A hσ (hu m)
  | @hop σ u w σ' τ τ' P Pa hs T αs τs j hj hin hout ih =>
      have hA := hout.read.wellFormed hσ
      obtain ⟨⟨T_d, hT, -, -⟩, hτs, hcl⟩ := Ty.WellFormed.adt_iff.mp hA
      have hτ : τ.WellFormed D Δ := hτs _ (List.mem_of_getElem? hj)
      have hc1 := hcov (T, j, Pa) List.mem_cons_self T_d hT
      have hin' := ih hτ (fun h hh => hcov h (List.mem_cons_of_mem _ hh)) hw hc hu
      obtain ⟨αs', rfl⟩ := listOfOpt_m585 hcl
      obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hj
      intro m
      refine hout.subAnyM_m595A hσ fun Α => ?_
      refine .adt (αs := αs') (αs' := αs') rfl rfl hT rfl (by simp) (fun i hi => LftComp.refl_self)
        (fun k hk => ?_)
      by_cases hkj : j = k
      · subst hkj
        simp only [List.getElem_set_self]
        rw [hc1]
        exact .covariant (hin' _ ∅)
      · simp only [List.getElem_set_ne hkj]
        exact SubtypeMV.refl_self

/-- **Raising a covariant type argument of an ADT — a `Call` parameter or not — is a supertype at
    EVERY index** (`BC.SubtypeTF.adtArgStep_m585` with the `fnptr` clause discharged by the
    argument's `fnptr`-mode raise). -/
theorem SubtypeTF.adtArgStepC_m595A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} {j : Nat}
    {τ τ' : Ty} (hT : D.HasTypeDecl T T_d) (hj : τs[j]? = some τ)
    (hcov : T_d.tyVarVariance j = .covariant)
    (hsub : SubtypeTF D Δ Γ ∅ τ τ') (hsubM : SubtypeM D Δ Γ ∅ .fnptr τ τ')
    (hwf : ∀ x ∈ τs, x.WellFormed D Δ) (hwf' : τ'.WellFormed D Δ) :
    SubtypeTF D Δ Γ Α (.adt T (αs.map LftVar.ofOpt) τs)
      (.adt T (αs.map LftVar.ofOpt) (τs.set j τ')) := by
  obtain ⟨hjl, hτ⟩ := List.getElem?_eq_some_iff.mp hj
  refine .adt (αs := αs) (αs' := αs) (τs := τs) (τs' := τs.set j τ') rfl rfl hT rfl
    (fun i hi => LftComp.refl_self) (by simp) (fun k hk => ?_) (fun k hk hcall => ?_)
    (fun k hk => ?_) (fun k hk => hwf _ (List.getElem_mem hk))
  · by_cases hkj : j = k
    · subst hkj
      simp only [List.getElem_set_self]
      rw [hcov, hτ]
      exact .covariant hsub
    · simp only [List.getElem_set_ne hkj]
      exact SubtypeVTF.refl_m585
  · by_cases hkj : j = k
    · subst hkj
      simp only [List.getElem_set_self]
      rw [hcov, hτ]
      exact .covariant hsubM
    · simp only [List.getElem_set_ne hkj]
      exact SubtypeMV.refl_self
  · by_cases hkj : j = k
    · subst hkj
      simp only [List.getElem_set_self]
      exact hwf'
    · simp only [List.getElem_set_ne hkj]
      exact hwf _ (List.getElem_mem (by simpa using hk))

/-- **The trans-free raise at a covariant multi-hop location through `Call` parameters** (E-CALL;
    `BC.Ty.ReplLs_m595A.subAny` with call hops: the node step also holds in every core mode — e.g. the
    congruence step `BC.SubtypeM.mbCongDead_m595A` — Dead-Right / Bot are not `fnptr` rules). -/
theorem Ty.ReplLs_m595A.subAnyC {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {σ u w σ' : Ty}
    {P : PathElems} {hs : Hops_m595A} (h : Ty.ReplLs_m595A σ P hs u w σ')
    (hσ : σ.WellFormed D Δ) (hcov : CovHsV_m595A D hs) (hw : w.WellFormed D Δ) (hc : Compat D u w)
    (hu : ∀ Α, SubtypeTF D Δ Γ Α u w) (huM : ∀ m Α, SubtypeM D Δ Γ Α m u w) :
    ∀ Α, SubtypeTF D Δ Γ Α σ σ' := by
  induction h with
  | x h => exact h.subAny hσ hu
  | @hop σ u w σ' τ τ' P Pa hs T αs τs j hj hin hout ih =>
      have hA := hout.read.wellFormed hσ
      obtain ⟨⟨T_d, hT, -, -⟩, hτs, hcl⟩ := Ty.WellFormed.adt_iff.mp hA
      have hτ : τ.WellFormed D Δ := hτs _ (List.mem_of_getElem? hj)
      obtain ⟨hτ', -⟩ := hin.wf hτ hw hc
      have hc1 := hcov (T, j, Pa) List.mem_cons_self T_d hT
      have hcov' : CovHsV_m595A D hs := fun h hh => hcov h (List.mem_cons_of_mem _ hh)
      have hin' := ih hτ hcov' hw hc hu huM
      have hinM := hin.subAnyM hτ hcov' hw hc huM
      obtain ⟨αs', rfl⟩ := listOfOpt_m585 hcl
      exact hout.subAny hσ fun Α =>
        SubtypeTF.adtArgStepC_m595A hT hj hc1 (hin' ∅) (hinM .fnptr ∅) hτs hτ'

/-- **The congruence node step into a dead region, in every core mode** (the `fnptr`-valid twin of
    `BC.SubtypeTF.mbCongDead_m595A`: Subtype-MutableBorrow carries no mode guard). -/
theorem SubtypeM.mbCongDead_m595A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {rX r : Option Lifetime} {P C : Ty} (hd : LftDead Γ r) :
    SubtypeM D Δ Γ Α m (.mutBorrow (LftVar.ofOpt rX) P C) (.mutBorrow (LftVar.ofOpt r) P C) :=
  .mutBorrow (α := rX) (β := r) (τ_p := P) (τ'_p := P) (τ_c := C) (τ'_c := C)
    (by simp only [LftVar.monadLift_eq_ofOpt]) (by simp only [LftVar.monadLift_eq_ofOpt])
    (.deadLe hd) .refl .refl

/-- Proof-only (round m595A, E-CALL): **a congruent decomposition of a CORE subtyping in a mode `m`**
    along an extended path (`BC.CongrX_m571A`'s steps with the core rules; used in the `fnptr` mode for
    the `Call` clause of Subtype-Adt, which is a core judgement). -/
inductive CongrXM_m595A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (m : SubtypeMode) :
    LftSet → Ty → Ty → PathElems → Ty → Ty → LftSet → Prop
  | nil {Α : LftSet} {σ τ : Ty} : SubtypeM D Δ Γ Α m σ τ → CongrXM_m595A D Δ Γ m Α σ τ [] σ τ Α
  | box {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems} :
      CongrXM_m595A D Δ Γ m Α σ τ P u t Α' →
      CongrXM_m595A D Δ Γ m Α (.box σ) (.box τ) (.deref :: P) u t Α'
  | mutBorrow {Α Α' : LftSet} {α β : Option Lifetime} {τ_p τ'_p σ τ u t : Ty} {P : PathElems} :
      LftGe Γ α β → SubtypeM D Δ Γ ∅ m τ'_p τ_p →
      CongrXM_m595A D Δ Γ m (LftSet.filterLe Γ α Α) σ τ P u t Α' →
      CongrXM_m595A D Δ Γ m Α (.mutBorrow (LftVar.ofOpt α) τ_p σ)
        (.mutBorrow (LftVar.ofOpt β) τ'_p τ) (.deref :: P) u t Α'
  | tuple {Α Α' : LftSet} {τs τs' : List Ty} {i : Nat} {σ τ u t : Ty} {P : PathElems} :
      τs[i]? = some σ → τs'[i]? = some τ → (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), SubtypeM D Δ Γ Α m τs[j] τs'[j]) →
      CongrXM_m595A D Δ Γ m Α σ τ P u t Α' →
      CongrXM_m595A D Δ Γ m Α (.tuple τs) (.tuple τs') (.field i :: P) u t Α'
  | cons {Α Α' : LftSet} {T : String} {n : Nat} {τs τs' υs υs' : List Ty} {k : Nat}
      {σ τ u t : Ty} {P : PathElems} :
      υs[k]? = some σ → υs'[k]? = some τ → (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlen : υs.length = υs'.length) →
      (∀ j (hj : j < υs.length), SubtypeM D Δ Γ Α m υs[j] υs'[j]) →
      CongrXM_m595A D Δ Γ m Α σ τ P u t Α' →
      CongrXM_m595A D Δ Γ m Α (.cons T n τs υs) (.cons T n τs' υs') (.field k :: P) u t Α'
  | mutLoan {Α Α' : LftSet} {α β : Option Lifetime} {σ τ u t : Ty} {P : PathElems} :
      LftLe Γ α β → CongrXM_m595A D Δ Γ m Α σ τ P u t Α' →
      CongrXM_m595A D Δ Γ m Α (.mutLoan (LftVar.ofOpt α) σ) (.mutLoan (LftVar.ofOpt β) τ)
        (.loan :: P) u t Α'
  | shrLoan {Α Α' : LftSet} {α β : Option Lifetime} {σ τ u t : Ty} {P : PathElems} :
      LftLe Γ α β → CongrXM_m595A D Δ Γ m (Α ∪ {β}) σ τ P u t Α' →
      CongrXM_m595A D Δ Γ m Α (.shrLoan (LftVar.ofOpt α) σ) (.shrLoan (LftVar.ofOpt β) τ)
        (.loan :: P) u t Α'
  | ite0 {Α Α' : LftSet} {s : SymbolicId} {σ₀ σ₁ τ₀ τ₁ u t : Ty} {P : PathElems} :
      SubtypeM D Δ Γ Α m σ₁ τ₁ → CongrXM_m595A D Δ Γ m Α σ₀ τ₀ P u t Α' →
      CongrXM_m595A D Δ Γ m Α (.ifThenElse s σ₀ σ₁) (.ifThenElse s τ₀ τ₁) (.field 0 :: P) u t Α'
  | ite1 {Α Α' : LftSet} {s : SymbolicId} {σ₀ σ₁ τ₀ τ₁ u t : Ty} {P : PathElems} :
      SubtypeM D Δ Γ Α m σ₀ τ₀ → CongrXM_m595A D Δ Γ m Α σ₁ τ₁ P u t Α' →
      CongrXM_m595A D Δ Γ m Α (.ifThenElse s σ₀ σ₁) (.ifThenElse s τ₀ τ₁) (.field 1 :: P) u t Α'
  | resCur {Α Α' : LftSet} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f u t : Ty}
      {P : PathElems} :
      LftLe Γ α α' → LftGe Γ β β' → SubtypeM D Δ Γ ∅ m τ'_f τ_f →
      CongrXM_m595A D Δ Γ m (LftSet.filterLe Γ β Α) τ_p τ'_p P u t Α' →
      CongrXM_m595A D Δ Γ m Α (.resBorrow (LftVar.ofOpt α) τ_p (LftVar.ofOpt β) τ_f)
        (.resBorrow (LftVar.ofOpt α') τ'_p (LftVar.ofOpt β') τ'_f) (.loan :: P) u t Α'
  | resFut {Α Α' : LftSet} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f u t : Ty}
      {P : PathElems} :
      LftGe Γ α α' → LftLe Γ β β' → SubtypeM D Δ Γ ∅ m τ'_p τ_p →
      SubtypeM D Δ Γ (LftSet.filterLe Γ α Α) m τ_c τ'_c →
      CongrXM_m595A D Δ Γ m Α τ_f τ'_f P u t Α' →
      CongrXM_m595A D Δ Γ m Α (.resLoan (LftVar.ofOpt α) τ_p τ_c (LftVar.ofOpt β) τ_f)
        (.resLoan (LftVar.ofOpt α') τ'_p τ'_c (LftVar.ofOpt β') τ'_f) (.loan :: P) u t Α'
  | resCurL {Α Α' : LftSet} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f u t : Ty}
      {P : PathElems} :
      LftGe Γ α α' → LftLe Γ β β' → SubtypeM D Δ Γ ∅ m τ'_p τ_p →
      SubtypeM D Δ Γ Α m τ_f τ'_f →
      CongrXM_m595A D Δ Γ m (LftSet.filterLe Γ α Α) τ_c τ'_c P u t Α' →
      CongrXM_m595A D Δ Γ m Α (.resLoan (LftVar.ofOpt α) τ_p τ_c (LftVar.ofOpt β) τ_f)
        (.resLoan (LftVar.ofOpt α') τ'_p τ'_c (LftVar.ofOpt β') τ'_f) (.deref :: P) u t Α'

namespace CongrXM_m595A

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode}

/-- **The two-sided rebuild of a core-mode decomposition.** -/
theorem replace2 {Α Α' : LftSet} {σ τ u t : Ty} {P : PathElems}
    (h : CongrXM_m595A D Δ Γ m Α σ τ P u t Α') :
    ∀ {w' τ'}, Ty.ReplX_m571A τ P t w' τ' → ∀ {w σ'}, Ty.ReplX_m571A σ P u w σ' →
      SubtypeM D Δ Γ Α' m w w' → SubtypeM D Δ Γ Α m σ' τ' := by
  induction h with
  | nil _ =>
      intro w' τ' ht w σ' hr hw
      cases ht
      cases hr
      exact hw
  | box _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | box ht' =>
          cases hr with
          | box hr' => exact .box rfl rfl (ih ht' hr' hw)
  | @mutBorrow Α Α' α β τ_p τ'_p σ₀ τ₀ u t P hge hp _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | mutBorrow ht' =>
          cases hr with
          | mutBorrow hr' =>
              exact .mutBorrow (α := α) (β := β) (by simp only [LftVar.monadLift_eq_ofOpt])
                (by simp only [LftVar.monadLift_eq_ofOpt]) hge hp (ih ht' hr' hw)
  | @tuple Α Α' τs τs' i σ₀ τ₀ u t P hget hget' hlen hall _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | @tuple _ _ τ₁ τ₁' _ _ _ hg' ht' =>
          rw [hget'] at hg'
          cases hg'
          cases hr with
          | @tuple _ _ σ₁ σ₁' _ _ _ hg hr' =>
              rw [hget] at hg
              cases hg
              refine .tuple rfl rfl (by simpa using hlen) fun j hj => ?_
              have hj' : j < τs.length := by simpa using hj
              by_cases hji : j = i
              · subst hji
                simp only [List.getElem_set_self]
                exact ih ht' hr' hw
              · simp only [List.getElem_set_ne (Ne.symm hji)]
                exact hall j hj'
  | @cons Α Α' T n τs τs' υs υs' k σ₀ τ₀ u t P hget hget' hlenτ hcomp hlen hall _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | @cons _ _ _ _ _ τ₁ τ₁' _ _ _ hg' ht' =>
          rw [hget'] at hg'
          cases hg'
          cases hr with
          | @cons _ _ _ _ _ σ₁ σ₁' _ _ _ hg hr' =>
              rw [hget] at hg
              cases hg
              refine .cons rfl rfl hlenτ hcomp (by simpa using hlen) (fun j hj => ?_)
              have hj' : j < υs.length := by simpa using hj
              by_cases hjk : j = k
              · subst hjk
                simp only [List.getElem_set_self]
                exact ih ht' hr' hw
              · simp only [List.getElem_set_ne (Ne.symm hjk)]
                exact hall j hj'
  | @mutLoan Α Α' α β σ₀ τ₀ u t P hle _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | mutLoan ht' =>
          cases hr with
          | mutLoan hr' =>
              exact .mutLoan (α := α) (β := β) (by simp only [LftVar.monadLift_eq_ofOpt])
                (by simp only [LftVar.monadLift_eq_ofOpt]) hle (ih ht' hr' hw)
  | @shrLoan Α Α' α β σ₀ τ₀ u t P hle _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | @shrLoan _ _ τ₁' _ _ _ ht' =>
          cases hr with
          | @shrLoan _ _ σ₁' _ _ _ hr' =>
              exact .shrLoan (α := α) (β := β) (τ := σ₁') (τ' := τ₁')
                (by simp only [LftVar.monadLift_eq_ofOpt])
                (by simp only [LftVar.monadLift_eq_ofOpt]) hle (ih ht' hr' hw)
  | ite0 h₁ _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | ite0 ht' =>
          cases hr with
          | ite0 hr' => exact .ifThenElse rfl rfl (ih ht' hr' hw) h₁
  | ite1 h₀ _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | ite1 ht' =>
          cases hr with
          | ite1 hr' => exact .ifThenElse rfl rfl h₀ (ih ht' hr' hw)
  | @resCur Α Α' α α' β β' τ_p τ'_p τ_f τ'_f u t P hle hge hf _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | resCur ht' =>
          cases hr with
          | resCur hr' =>
              exact .resBorrow (α := α) (α' := α') (β := β) (β' := β')
                (by simp only [LftVar.monadLift_eq_ofOpt]) (by simp only [LftVar.monadLift_eq_ofOpt])
                hle hge (ih ht' hr' hw) hf
  | @resFut Α Α' α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f u t P hge hle hp hc _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | resFut ht' =>
          cases hr with
          | resFut hr' =>
              exact .resLoan (α := α) (α' := α') (β := β) (β' := β')
                (by simp only [LftVar.monadLift_eq_ofOpt]) (by simp only [LftVar.monadLift_eq_ofOpt])
                hge hle hp hc (ih ht' hr' hw)
  | @resCurL Α Α' α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f u t P hge hle hp hf _ ih =>
      intro w' τ' ht w σ' hr hw
      cases ht with
      | resCurL ht' =>
          cases hr with
          | resCurL hr' =>
              exact .resLoan (α := α) (α' := α') (β := β) (β' := β')
                (by simp only [LftVar.monadLift_eq_ofOpt]) (by simp only [LftVar.monadLift_eq_ofOpt])
                hge hle hp (ih ht' hr' hw) hf

end CongrXM_m595A

/-- **The two-sided rebuild through ONE hop at a `Call` parameter** (E-CALL): the two-path
    decomposition down to the ADT pair, Subtype-Adt at the covariant CALL argument `j`, whose two
    comparisons — the regular trans-free one and the `fnptr`-mode core one (`Call` clause) — are both
    decomposed along the same path `Pa` (`CongrLs` without further hops, `CongrXM` in mode `fnptr`);
    the replaced leaves related in both modes. -/
theorem CongrLs_m595A.replace2Call_m595A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α₁ Α' Α'' : LftSet} {σ τ u t w w' σ' τ' : Ty} {Ps Pt Pa : PathElems} {T : String}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty} {j : Nat} {σj τj : Ty}
    (hT : D.HasTypeDecl T T_d) (hgs : τs[j]? = some σj) (hgt : τs'[j]? = some τj)
    (hcov : T_d.tyVarVariance j = .covariant)
    (hlenα : αs.length = αs'.length)
    (hlft : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hargs : ∀ k (hk : k < τs.length), SubtypeVTF D Δ Γ (T_d.tyVarVariance k) τs[k] τs'[k])
    (hcall : ∀ k (hk : k < τs.length), T_d.varIsCall k = true →
      SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance k) τs[k] τs'[k])
    (hwτ' : ∀ k (hk : k < τs'.length), Ty.WellFormed D Δ τs'[k])
    (hwτ : ∀ k (hk : k < τs.length), Ty.WellFormed D Δ τs[k])
    (hout : CongrP_m595A D Δ Γ Α σ τ Ps Pt (.adt T (αs.map LftVar.ofOpt) τs)
      (.adt T (αs'.map LftVar.ofOpt) τs') Α₁)
    (hin : CongrLs_m595A D Δ Γ ∅ σj τj Pa Pa [] [] u t Α')
    (hinM : CongrXM_m595A D Δ Γ .fnptr ∅ σj τj Pa u t Α'')
    (hww : w.WellFormed D Δ) (hww' : w'.WellFormed D Δ) (hcu : Compat D u w)
    (hct : Compat D t w') (hw : SubtypeTF D Δ Γ Α' w w') (hwM : SubtypeM D Δ Γ Α'' .fnptr w w')
    (ht : Ty.ReplLs_m595A τ Pt [(T, j, Pa)] t w' τ')
    (hr : Ty.ReplLs_m595A σ Ps [(T, j, Pa)] u w σ') : SubtypeTF D Δ Γ Α σ' τ' := by
  cases ht with
  | @hop _ _ _ _ τ₁ τ₁' _ _ _ _ αsT τsT _ hg' hin' hout' =>
      obtain ⟨-, hαT, hτT⟩ := Ty.adt.inj (hout.readT.det_m585 hout'.read).symm
      subst αsT τsT
      rw [hgt] at hg'
      cases hg'
      cases hr with
      | @hop _ _ _ _ σ₁ σ₁' _ _ _ _ αsS τsS _ hg hin'' hout'' =>
          obtain ⟨-, hαS, hτS⟩ := Ty.adt.inj (hout.readS.det_m585 hout''.read).symm
          subst αsS τsS
          rw [hgs] at hg
          cases hg
          obtain ⟨hjs, hσjEq⟩ := List.getElem?_eq_some_iff.mp hgs
          obtain ⟨hjt, hτjEq⟩ := List.getElem?_eq_some_iff.mp hgt
          have hσjwf : σj.WellFormed D Δ := hσjEq ▸ hwτ j hjs
          have hτjwf : τj.WellFormed D Δ := hτjEq ▸ hwτ' j hjt
          obtain ⟨hσ₁wf, -⟩ := hin''.wf hσjwf hww hcu
          obtain ⟨hτ₁wf, -⟩ := hin'.wf hτjwf hww' hct
          have hsub := hin.replace2 hww hww' hcu hct hw hin' hin''
          have hsubM : SubtypeM D Δ Γ ∅ .fnptr σ₁' τ₁' := by
            cases hin' with
            | x hin' =>
                cases hin'' with
                | x hin'' => exact hinM.replace2 hin' hin'' hwM
          refine hout.replace2 hout' hout'' (.adt (αs := αs) (αs' := αs')
            (τs := τs.set j σ₁') (τs' := τs'.set j τ₁') rfl rfl hT hlenα hlft
            (by simp [hlenτ]) (fun k hk => ?_) (fun k hk hk' => ?_) (fun k hk => ?_)
            (fun k hk => ?_))
          · have hk' : k < τs.length := by simpa using hk
            by_cases hkj : j = k
            · subst hkj
              simp only [List.getElem_set_self]
              rw [hcov]
              exact .covariant hsub
            · simp only [List.getElem_set_ne hkj]
              exact hargs k hk'
          · have hk2 : k < τs.length := by simpa using hk
            by_cases hkj : j = k
            · subst hkj
              simp only [List.getElem_set_self]
              rw [hcov]
              exact .covariant hsubM
            · simp only [List.getElem_set_ne hkj]
              exact hcall k hk2 hk'
          · by_cases hkj : j = k
            · subst hkj
              simp only [List.getElem_set_self]
              exact hτ₁wf
            · simp only [List.getElem_set_ne hkj]
              exact hwτ' k (by simpa using hk)
          · by_cases hkj : j = k
            · subst hkj
              simp only [List.getElem_set_self]
              exact hσ₁wf
            · simp only [List.getElem_set_ne hkj]
              exact hwτ k (by simpa using hk)

/-! ### The LIFETIME-PARAMETER class (E-LP): node step and rebuild at an ADT image -/

/-- **Erasing a covariant lifetime argument of an ADT is a supertype at EVERY index**
    (Subtype-Adt; Lft-Dead-Le at the erased argument, everything else by reflexivity). -/
theorem SubtypeTF.adtLftStep_m595A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} {i : Nat}
    (hT : D.HasTypeDecl T T_d) (hvar : T_d.lftVariance i = .covariant)
    (hwf : ∀ x ∈ τs, x.WellFormed D Δ) :
    SubtypeTF D Δ Γ Α (.adt T (αs.map LftVar.ofOpt) τs)
      (.adt T ((αs.set i none).map LftVar.ofOpt) τs) := by
  refine .adt (αs := αs) (αs' := αs.set i none) (τs := τs) (τs' := τs) rfl rfl hT (by simp)
    (fun k hk => ?_) rfl (fun k hk => SubtypeVTF.refl_m585) (fun k hk _ => SubtypeMV.refl_self)
    (fun k hk => hwf _ (List.getElem_mem hk)) (fun k hk => hwf _ (List.getElem_mem hk))
  rw [List.getElem_set]
  split
  · rename_i hik
    subst hik
    rw [hvar]
    exact .deadLe (.emptyDead rfl)
  · exact LftComp.refl_self

/-- Proof-only (round m595A): **the premises of Subtype-Adt between two ADT types** (an `adt`-shaped
    leaf of a decomposition, made explicit). -/
def AdtLeaf_m595A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T : String)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Ty) : Prop :=
  ∃ T_d, D.HasTypeDecl T T_d ∧ ∃ hlenα : αs.length = αs'.length,
    (∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) ∧
    ∃ hlenτ : τs.length = τs'.length,
      (∀ k (hk : k < τs.length), SubtypeVTF D Δ Γ (T_d.tyVarVariance k) τs[k] τs'[k]) ∧
      (∀ k (hk : k < τs.length), T_d.varIsCall k = true →
        SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance k) τs[k] τs'[k]) ∧
      (∀ k (hk : k < τs'.length), Ty.WellFormed D Δ τs'[k]) ∧
      (∀ k (hk : k < τs.length), Ty.WellFormed D Δ τs[k])

namespace AdtLeaf_m595A

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T : String}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}

/-- An `adt` leaf is a subtyping at every index (Subtype-Adt reads no index). -/
theorem toTF (h : AdtLeaf_m595A D Δ Γ T αs αs' τs τs') (Α : LftSet) :
    SubtypeTF D Δ Γ Α (.adt T (αs.map LftVar.ofOpt) τs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
  obtain ⟨T_d, hT, hlenα, hlft, hlenτ, hargs, hcall, hw', hw⟩ := h
  exact .adt rfl rfl hT hlenα hlft hlenτ hargs hcall hw' hw

/-- **The rebuild of an `adt` leaf with the same lifetime argument erased on both sides** (E-LP:
    the two replacements `u ↦ u[i ↦ ∅]`, `t ↦ t[i ↦ ∅]` stay related, any variance). -/
theorem setLft (h : AdtLeaf_m595A D Δ Γ T αs αs' τs τs') (i : Nat) :
    AdtLeaf_m595A D Δ Γ T (αs.set i none) (αs'.set i none) τs τs' := by
  obtain ⟨T_d, hT, hlenα, hlft, hlenτ, hargs, hcall, hw', hw⟩ := h
  refine ⟨T_d, hT, by simp [hlenα], fun k hk => ?_, hlenτ, hargs, hcall, hw', hw⟩
  have hk' : k < αs.length := by simpa using hk
  rw [List.getElem_set, List.getElem_set]
  split
  · exact LftComp.refl_self
  · exact hlft k hk'

end AdtLeaf_m595A

/-! ### Node steps (NF-IMG / DR-RUN-C) -/

/-- **The congruence node step into a dead region** (DR-RUN-C, m594I's `node_cong`): shortening a
    mutable borrow's region to a DEAD one, promise and current kept, is a supertype at EVERY index —
    no forgettability read. -/
theorem SubtypeTF.mbCongDead_m595A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {rX r : Option Lifetime} {P C : Ty} (hd : LftDead Γ r) (hwf : P.WellFormed D Δ) :
    SubtypeTF D Δ Γ Α (.mutBorrow (LftVar.ofOpt rX) P C) (.mutBorrow (LftVar.ofOpt r) P C) :=
  .mutBorrow (α := rX) (β := r) (τ_p := P) (τ'_p := P) (τ_c := C) (τ'_c := C)
    (by simp only [LftVar.monadLift_eq_ofOpt]) (by simp only [LftVar.monadLift_eq_ofOpt])
    (.deadLe hd) (.refl rfl) (.refl rfl) hwf

/-- Proof-only (round m595A, NF-IMG relaxation requested by the orchestrator after m594I): **a level's
    node step** — the stale image `u` is forgettable at some index (the old NF-IMG premise: with a DEAD
    mutable-borrow target the step is Dead-Right, `BC.SubtypeTF.drStep_m571A`) OR `u ≤ w` holds at
    every index directly (a congruence step `BC.SubtypeTF.mbCongDead_m595A` — DR-RUN-C — an
    `adt` erasure `BC.SubtypeTF.adtLftStep_m595A` — E-LP — or any other index-free step). -/
def NodeStep_m595A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (u w : Ty) : Prop :=
  (∃ Α₁, Forgettable D Δ Γ Α₁ false u) ∨ ∀ Α, SubtypeTF D Δ Γ Α u w

/-- **A node step into a dead mutable-borrow target holds at every index.** -/
theorem NodeStep_m595A.toAny {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed)
    {rX r : Option Lifetime} {τmp τmc PM CM : Ty}
    (h : NodeStep_m595A D Δ Γ (.mutBorrow (LftVar.ofOpt rX) τmp τmc)
      (.mutBorrow (LftVar.ofOpt r) PM CM))
    (hwu : (Ty.mutBorrow (LftVar.ofOpt rX) τmp τmc).WellFormed D Δ)
    (hwt : (Ty.mutBorrow (LftVar.ofOpt r) PM CM).WellFormed D Δ) (hd : LftDead Γ r)
    (hc : Compat D (.mutBorrow (LftVar.ofOpt rX) τmp τmc) (.mutBorrow (LftVar.ofOpt r) PM CM)) :
    ∀ Α, SubtypeTF D Δ Γ Α (.mutBorrow (LftVar.ofOpt rX) τmp τmc)
      (.mutBorrow (LftVar.ofOpt r) PM CM) := by
  rcases h with ⟨Α₁, hf⟩ | h
  · exact fun Α => SubtypeTF.drStep_m571A hd (Forgettable.mbAny_m571A hD hwu hf Α false)
      (Ty.WellFormed.mutBorrow_iff.mp hwt).1 hc
  · exact h

/-- The old NF-IMG premise is a node step. -/
theorem Forgettable.nodeStep_m595A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α₁ : LftSet}
    {u w : Ty} (h : Forgettable D Δ Γ Α₁ false u) : NodeStep_m595A D Δ Γ u w :=
  .inl ⟨Α₁, h⟩

end BorrowCheck.BC

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ### Re-checks of a write at a path through live reservations -/

/-- **The re-check of a re-chosen node below a decomposed typing** (round m595A; the premise
    `∀ c', Write cX SY Y' c' → Subtype Ι c'.toBC σ'` of w2's DR-RUN-J levels): the content `cX` holds
    `Y` at the `SLPathRX_m585` path `SY` (BC path `SY'`, live reservations crossed — E-RLT), `Y'`'s
    view replaces `Y`'s at the location `(LY, hsS)` (multi-hop — E-MULTIHOP), the typing `cX ≤ σX` is
    decomposed by a two-path multi-hop congruence (peels / activation — E-PEEL) down to `uY ≤ tX`, and
    `σ'` replaces `tX` by `w'` with `w ≤ w'` at the reached index. -/
theorem Value.SLPathRX_m585.recheck_m595A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {cX Y Y' : Value} {SY : PathElems} {SY' LY Pt : BC.PathElems} {hsS hsT : BC.Hops_m595A}
    {σX σ' uY tX w w' : BC.Ty} {Ι Β : BC.LftSet}
    (hP : cX.SLPathRX_m585 SY SY') (hrY : Read cX SY Y)
    (hc : BC.CongrLs_m595A D Δ Γ Ι cX.toBC σX (SY' ++ LY) Pt hsS hsT uY tX Β)
    (hY : BC.Ty.ReplLs_m595A Y.toBC LY hsS uY w Y'.toBC)
    (ht : BC.Ty.ReplLs_m595A σX Pt hsT tX w' σ')
    (hww : w.WellFormed D Δ) (hww' : w'.WellFormed D Δ) (hcu : BC.Compat D uY w)
    (hct : BC.Compat D tX w') (hw : BC.SubtypeTF D Δ Γ Β w w') :
    ∀ c', Write cX SY Y' c' → BC.SubtypeTF D Δ Γ Ι c'.toBC σ' :=
  fun _ hwr => hc.replace2 hww hww' hcu hct hw ht (BC.Ty.ReplLs_m595A.append (hP.write_toBC hrY hwr) hY)

/-- **The re-check with the typing's target unchanged** (round m595A; E-FIELD: the acceptance of a
    re-chosen node `Y'` by the RE-HEADED field type `F'`, from a decomposition of `f ≤ F'` — the
    re-headed field typing `Env.foldFieldRaise_m595A`, made trans-free by `BC.Subtype.toTransFree` —
    down to `Y`'s location, whose target leaf `tX` already accepts `Y'`'s new node `w`). -/
theorem Value.SLPathRX_m585.recheckSelf_m595A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {cX Y Y' : Value} {SY : PathElems} {SY' LY Pt : BC.PathElems} {hsS hsT : BC.Hops_m595A}
    {σX uY tX w : BC.Ty} {Ι Β : BC.LftSet}
    (hP : cX.SLPathRX_m585 SY SY') (hrY : Read cX SY Y)
    (hc : BC.CongrLs_m595A D Δ Γ Ι cX.toBC σX (SY' ++ LY) Pt hsS hsT uY tX Β)
    (hY : BC.Ty.ReplLs_m595A Y.toBC LY hsS uY w Y'.toBC)
    (hww : w.WellFormed D Δ) (hwt : tX.WellFormed D Δ) (hcu : BC.Compat D uY w)
    (hw : BC.SubtypeTF D Δ Γ Β w tX) :
    ∀ c', Write cX SY Y' c' → BC.SubtypeTF D Δ Γ Ι c'.toBC σX :=
  fun _ hwr => hc.replaceS hww hwt hcu hw (BC.Ty.ReplLs_m595A.append (hP.write_toBC hrY hwr) hY)

/-- **The re-check of a `⊥`-wrap at a path through live reservations** (round m595A; E-RLT: the
    terminal `⊥`-wrap of `Z` — `M` or any judged node — at an `SLPathRX_m585` path, below an
    `RL(true)`): the decomposition reaches `Z`'s view `Z.toBC ≤ tX`; `σ'` replaces `tX` by `w'` with
    `⊥ τ_b ≤ w'` (Dead-Right into a dead image, Subtype-Bot, …). -/
theorem Value.SLPathRX_m585.recheckBot_m595A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {cX Z : Value} {SZ : PathElems} {SZ' Pt : BC.PathElems} {hsT : BC.Hops_m595A}
    {σX σ' tX w' τ_b : BC.Ty} {Ι Β : BC.LftSet}
    (hP : cX.SLPathRX_m585 SZ SZ') (hrZ : Read cX SZ Z)
    (hc : BC.CongrLs_m595A D Δ Γ Ι cX.toBC σX SZ' Pt [] hsT Z.toBC tX Β)
    (ht : BC.Ty.ReplLs_m595A σX Pt hsT tX w' σ')
    (hwb : (BC.Ty.bot τ_b).WellFormed D Δ) (hww' : w'.WellFormed D Δ)
    (hcu : BC.Compat D Z.toBC (.bot τ_b)) (hct : BC.Compat D tX w')
    (hw : BC.SubtypeTF D Δ Γ Β (.bot τ_b) w') :
    ∀ c', Write cX SZ (.bot (some Z) τ_b) c' → BC.SubtypeTF D Δ Γ Ι c'.toBC σ' :=
  hP.recheck_m595A (Y' := .bot (some Z) τ_b) (w := .bot τ_b) (LY := []) hrZ
    (by rw [List.append_nil]; exact hc)
    (by simp only [Value.toBC]; exact .x .nil) ht hwb hww' hcu hct hw

/-! ### Locations in re-chosen levels -/

/-- The BC view (header) of a re-chosen activated node is the replacement of the old one at a
    multi-hop location inside the header's current / future (`loan`). -/
theorem Value.replLs_toBC_m595A {X : Value} {σ u w τ' : BC.Ty} {P : BC.PathElems}
    {hs : BC.Hops_m595A} (hst : X.actStored = some σ)
    (h : BC.Ty.ReplLs_m595A X.comp_m571A P hs u w τ') :
    BC.Ty.ReplLs_m595A X.toBC (.loan :: P) hs u w (X.setComp_m571A τ').toBC :=
  BC.Ty.ReplLs_m595A.append (P := [.loan]) (Value.replX_toBC_m571A hst .nil) h

/-- The stored type of a re-chosen activated node is the replacement of the old one at a multi-hop
    location behind `compStep`. -/
theorem Value.replLs_stored_m595A {X : Value} {σ u w τ' : BC.Ty} {P : BC.PathElems}
    {hs : BC.Hops_m595A} (hst : X.actStored = some σ)
    (h : BC.Ty.ReplLs_m595A X.comp_m571A P hs u w τ') :
    ∃ σ', (X.setComp_m571A τ').actStored = some σ' ∧
      BC.Ty.ReplLs_m595A σ (X.compStep_m571A :: P) hs u w σ' := by
  obtain ⟨σ', hs', hr⟩ := Value.replX_stored_m571A (P := []) hst
    (.nil (σ := X.comp_m571A) (w := τ'))
  exact ⟨σ', hs', BC.Ty.ReplLs_m595A.append (P := [X.compStep_m571A]) hr h⟩

/-- The BC view of a fold re-headed at a type argument (multi-hop below it). -/
theorem Value.foldArgView_m595A {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {j : Nat} {τj τj' u w : BC.Ty} {Pa : BC.PathElems} {hs : BC.Hops_m595A}
    (hj : τs[j]? = some τj) (h : BC.Ty.ReplLs_m595A τj Pa hs u w τj') :
    BC.Ty.ReplLs_m595A (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).toBC [] ((T, j, Pa) :: hs) u w
      (Value.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs ζ φ).toBC := by
  rw [Value.toBC_adt_folded_m460A, Value.toBC_adt_folded_m460A]
  exact .hop hj h .nil

/-! ### FOLD levels: the header data and the re-headed field typing -/

/-- **P-RELAX's header data for erasing one covariant lifetime argument** (E-LP at the fold level;
    the first, index-free disjunct of `Env.RelaxHeaderData`, Lft-Dead-Le; `Env.lpHeader_m581B` without
    its field-shape conditions). -/
theorem Env.relaxLftData_m595A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {Α : BC.LftSet}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    {ηs : List Lifetime} {i : Nat} (hvar : T_d.lftVariance i = .covariant)
    (hτwf : ∀ v ∈ τs, v.WellFormed D Δ.toBC) :
    Env.RelaxHeaderData D Δ Γh Α T T_d n αs (αs.set i none) τs τs ηs := by
  refine .inl ⟨(List.length_set ..).symm, rfl, fun j hj => ?_, fun j hj => BC.SubtypeMV.refl_self,
    fun j hj => .refl, hτwf⟩
  rw [List.getElem_set]
  split
  · rename_i hij
    subst hij
    rw [hvar]
    exact .deadLe (.emptyDead rfl)
  · exact BC.LftComp.refl_self

/-- **P-RELAX's header data for raising one covariant, non-call argument** (a copy of
    `Env.relaxArgData_m585`, which lives downstream in `FoldPassDrFold585.lean`; with a multi-hop
    location inside the argument the raise is `BC.Ty.ReplLs_m595A.subAny … ∅`). -/
theorem Env.relaxArgDataX_m595A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {Α : BC.LftSet}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    {ηs : List Lifetime} {j : Nat} {τj τj' : BC.Ty} (hj : τs[j]? = some τj)
    (hcov : T_d.tyVarVariance j = .covariant) (hnc : T_d.varIsCall j = false)
    (hsub : BC.SubtypeTF D Δ.toBC Γh ∅ τj τj') (hc : BC.Compat D τj τj')
    (hwf : ∀ v ∈ τs, v.WellFormed D Δ.toBC) (hwf' : τj'.WellFormed D Δ.toBC) :
    Env.RelaxHeaderData D Δ Γh Α T T_d n αs αs τs (τs.set j τj') ηs := by
  obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  refine .inl ⟨rfl, (List.length_set ..).symm, fun i hi => BC.LftComp.refl_self, fun k hk => ?_,
    fun k hk => ?_, fun v hv => ?_⟩
  · by_cases hkj : j = k
    · subst hkj
      simp only [List.getElem_set_self]
      unfold BC.TypeDecl.adtMode
      rw [hnc, hcov]
      exact .covariant hsub.toSubtype
    · simp only [List.getElem_set_ne hkj]
      exact BC.SubtypeMV.refl_self
  · by_cases hkj : j = k
    · subst hkj
      simpa only [List.getElem_set_self] using hc
    · simp only [List.getElem_set_ne hkj]
      exact .refl
  · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · exact hwf v hv
    · exact hwf'

/-- **P-RELAX's header data for raising one covariant argument, a `Call` parameter or not**
    (E-CALL at the fold level: the argument's mode `adt_mode` may be `fnptr`; the raise is given in
    every core mode, e.g. by `BC.Ty.ReplLs_m595A.subAnyM` from a congruence node step). -/
theorem Env.relaxArgDataC_m595A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {Α : BC.LftSet}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    {ηs : List Lifetime} {j : Nat} {τj τj' : BC.Ty} (hj : τs[j]? = some τj)
    (hcov : T_d.tyVarVariance j = .covariant)
    (hsub : ∀ m, BC.SubtypeM D Δ.toBC Γh ∅ m τj τj') (hc : BC.Compat D τj τj')
    (hwf : ∀ v ∈ τs, v.WellFormed D Δ.toBC) (hwf' : τj'.WellFormed D Δ.toBC) :
    Env.RelaxHeaderData D Δ Γh Α T T_d n αs αs τs (τs.set j τj') ηs := by
  obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  refine .inl ⟨rfl, (List.length_set ..).symm, fun i hi => BC.LftComp.refl_self, fun k hk => ?_,
    fun k hk => ?_, fun v hv => ?_⟩
  · by_cases hkj : j = k
    · subst hkj
      simp only [List.getElem_set_self]
      rw [hcov]
      exact .covariant (hsub _)
    · simp only [List.getElem_set_ne hkj]
      exact BC.SubtypeMV.refl_self
  · by_cases hkj : j = k
    · subst hkj
      simpa only [List.getElem_set_self] using hc
    · simp only [List.getElem_set_ne hkj]
      exact .refl
  · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · exact hwf v hv
    · exact hwf'

/-- **The re-headed field typing** (round m595A, E-FIELD; P-RELAX's derived field re-check,
    `Subtype.relaxFoldedHeaderData`): the unanchored fold re-headed by P-RELAX's header data keeps
    each field `f` typed by the RE-HEADED field type, whatever the number and positions of the
    parameter's occurrences in it. -/
theorem Env.foldFieldRaise_m595A {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {T_d : BC.TypeDecl} {k : Nat} {f : Value}
    (hT : D.HasTypeDecl T T_d) (hd : Env.RelaxHeaderData D Δ Γ Α T T_d n αs αs' τs τs' ηs)
    (hwf : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).WellFormed D Δ Γ Α ad)
    (hf : vs[k]? = some f)
    (hk' : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length) :
    BC.Subtype D Δ.toBC Γ Α f.toBC (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] := by
  obtain ⟨-, hwf'⟩ := Subtype.relaxFoldedHeaderData hD hT hd hwf
  obtain ⟨T_d', hT', -, -, -, -, -, -, -, -, hty, -, -⟩ := hwf'
  cases hT.unique hT'
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have h := hty rfl k hkv (by simpa using hk')
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at h
  rwa [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at h

/-! ### The ACT re-choice at a multi-hop location -/

/-- **The re-chosen component of an ACT level** (round m595A; the ACT premises of w2's DR-RUN-J
    levels): the component replaced at a covariant multi-hop location by a node step that holds at
    every index is a supertype at every index, well formed, compatible and valid. -/
theorem Value.compRaise_m595A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {X : Value}
    {P : BC.PathElems} {hs : BC.Hops_m595A} {u w τ' : BC.Ty}
    (h : BC.Ty.ReplLs_m595A X.comp_m571A P hs u w τ') (hcw : X.comp_m571A.WellFormed D Δ)
    (hcv : X.comp_m571A.ValidLifetimes Γ) (hcov : BC.CovHs_m595A D hs)
    (hw : w.WellFormed D Δ) (hwv : w.ValidLifetimes Γ) (hc : BC.Compat D u w)
    (hu : ∀ Α, BC.SubtypeTF D Δ Γ Α u w) :
    (∀ Α, BC.SubtypeTF D Δ Γ Α X.comp_m571A τ') ∧ τ'.WellFormed D Δ ∧
      BC.Compat D X.comp_m571A τ' ∧ τ'.ValidLifetimes Γ := by
  obtain ⟨h1, h2⟩ := h.wf hcw hw hc
  exact ⟨h.subAny hcw hcov hw hc hu, h1, h2, h.validLifetimes hcv hwv⟩

/-! ### The generalised chain with the E2 extensions -/

/-- Proof-only (round m597A): **the NORMED form of a mutable-borrow value** — its view set to `∅`, as
    ActNORM / NORM-F write it (DR-RUN-C's terminal); any other value unchanged. -/
def Value.normMB_m597A : Value → Value
  | .mutBorrow ℓ α₀ _ τ_p_0 τ_p w => .mutBorrow ℓ α₀ none τ_p_0 τ_p w
  | v => v

/-- Proof-only (round m595A): **the generalised DR-RUN chain with round E2's extensions**
    (`Env.DrChainG_m585` with: multi-hop locations `BC.Ty.ReplLs_m595A` / two-path multi-hop
    decompositions `BC.CongrLs_m595A` — E-MULTIHOP, E-PEEL incl. activation; the ACT leaf at an
    `SLPathRX_m585` path — E-RLT; the NF-IMG premise relaxed to a node step `BC.NodeStep_m595A` —
    DR-RUN-C). The dead image `t_M = &r mut (PM | CM)` is a parameter, as in `Env.DrChainG_m585`
    (which embeds: `Env.DrChainG_m585.toG2_m595A`). The LIFETIME-PARAMETER class (E-LP) changes the
    replaced node per level, so it is not a `t_M`-chain: its pieces (`BC.SubtypeTF.adtLftStep_m595A`,
    `BC.AdtLeaf_m595A.setLft`, `Env.relaxLftData_m595A`) feed w2's semantic `Env.DrChainJ_m593B`
    directly; so do E-FIELD's (`Env.foldFieldRaise_m595A`, `recheckSelf_m595A`). -/
inductive Env.DrChainG2_m595A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Mv : Value)
    (r : Option Lifetime) (PM CM : BC.Ty) :
    BC.LftSet → Value → Value → PathElems → BC.PathElems → BC.Hops_m595A → BC.Ty → Prop
  | actLeaf {Ι Β : BC.LftSet} {X cX : Value} {σX τ' : BC.Ty} {PX : PathElems}
      {PX' P₀ : BC.PathElems} {hs : BC.Hops_m595A} {rX : Option Lifetime} {τmp τmc : BC.Ty} :
      X.actStored = some σX → X.childAt .loan = some cX →
      cX.SLPathRX_m585 PX PX' →
      BC.CongrLs_m595A D Δ.toBC Γh Ι cX.toBC σX PX' (X.compStep_m571A :: P₀) [] hs Mv.toBC
        (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) Β →
      BC.NodeStep_m595A D Δ.toBC Γh (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      BC.Ty.ReplLs_m595A X.comp_m571A P₀ hs (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τ' →
      Env.DrChainG2_m595A D Δ Γh Mv r PM CM Ι X (X.setComp_m571A τ') (.loan :: PX) (.loan :: P₀) hs
        (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
  | actNode {Ι Β : BC.LftSet} {X cX Y Y' : Value} {σX τ' uY : BC.Ty} {SY PY : PathElems}
      {SY' P₀ LY : BC.PathElems} {hs hsY : BC.Hops_m595A} {rX : Option Lifetime} {τmp τmc : BC.Ty} :
      X.actStored = some σX → X.childAt .loan = some cX →
      cX.SLPathRX_m585 SY SY' → Read cX SY Y →
      BC.CongrLs_m595A D Δ.toBC Γh Ι cX.toBC σX (SY' ++ LY) (X.compStep_m571A :: P₀) hsY hs uY
        (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) Β →
      BC.NodeStep_m595A D Δ.toBC Γh (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      BC.Ty.ReplLs_m595A X.comp_m571A P₀ hs (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τ' →
      Env.DrChainG2_m595A D Δ Γh Mv r PM CM (Value.alphaAt Γh Ι cX SY) Y Y' PY LY hsY uY →
      Env.DrChainG2_m595A D Δ Γh Mv r PM CM Ι X (X.setComp_m571A τ') (.loan :: (SY ++ PY))
        (.loan :: P₀) hs (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
  | foldLeaf {Ι Α' : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)}
      {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {j k : Nat}
      {τj τj' : BC.Ty} {Pa : BC.PathElems} {hs : BC.Hops_m595A} {rK : Option Lifetime}
      {τmp τmc : BC.Ty} {f : Value} {Q : PathElems} {Q' : BC.PathElems} :
      τs[j]? = some τj → BC.Ty.ReplLs_m595A τj Pa hs (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τj' →
      BC.CovHs_m595A D ((T, j, Pa) :: hs) →
      BC.NodeStep_m595A D Δ.toBC Γh (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      vs[k]? = some f → f.SLPathFP Q Q' → Read f Q Mv →
      (∀ T_d, D.HasTypeDecl T T_d →
        ∃ hk' : k < (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some)).length,
          BC.SubtypeTF.DescTgt_m186B D Δ.toBC
            (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some))[k]
            (.mutBorrow (BC.LftVar.ofOpt r) PM CM) ∧
          (∀ w' σ', BC.Ty.LoanReplaceFP f.toBC Q' Mv.toBC w' σ' →
            BC.SubtypeTF D Δ.toBC Γh Α' w' (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
            BC.SubtypeTF D Δ.toBC Γh Ι σ'
              (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some))[k]) ∧
          BC.Forgettable D Δ.toBC Γh Α' false Mv.toBC ∧
          BC.Compat D Mv.toBC (.mutBorrow (BC.LftVar.ofOpt r) PM CM)) →
      Env.DrChainG2_m595A D Δ Γh Mv r PM CM Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ) (.field k :: Q) []
        ((T, j, Pa) :: hs) (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
  | foldNode {Ι : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {j k : Nat}
      {τj τj' uY : BC.Ty} {Pa LY : BC.PathElems} {hs hsY : BC.Hops_m595A} {rK : Option Lifetime}
      {τmp τmc : BC.Ty} {f Y Y' : Value} {P PY : PathElems} :
      τs[j]? = some τj → BC.Ty.ReplLs_m595A τj Pa hs (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τj' →
      BC.CovHs_m595A D ((T, j, Pa) :: hs) →
      BC.NodeStep_m595A D Δ.toBC Γh (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      vs[k]? = some f → f.LoanSpineAlong false P → Read f P Y →
      (∀ f', Write f P Y' f' → ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some)).length),
          BC.Subtype D Δ.toBC Γh Ι f'.toBC
            (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some))[k]) →
      Env.DrChainG2_m595A D Δ Γh Mv r PM CM (Value.alphaAt Γh Ι f P) Y Y' PY LY hsY uY →
      Env.DrChainG2_m595A D Δ Γh Mv r PM CM Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ) (.field k :: (P ++ PY)) []
        ((T, j, Pa) :: hs) (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
  /-- (round m597A, DR-RUN-C's fold terminal, crate NFF) the FOLD level re-headed as in `foldLeaf`,
      `M` at a loan spine of the field `k`, and the field with `M` NORMED (`Value.normMB_m597A`)
      accepted by the re-headed field type — NORM-F of `M` (no forgettability of `M` read). -/
  | foldNorm {Ι : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)}
      {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {j k : Nat}
      {τj τj' : BC.Ty} {Pa : BC.PathElems} {hs : BC.Hops_m595A} {rK : Option Lifetime}
      {τmp τmc : BC.Ty} {f : Value} {Q : PathElems} :
      τs[j]? = some τj → BC.Ty.ReplLs_m595A τj Pa hs (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τj' →
      BC.CovHs_m595A D ((T, j, Pa) :: hs) →
      BC.NodeStep_m595A D Δ.toBC Γh (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      vs[k]? = some f → f.LoanSpineAlong false Q → Read f Q Mv →
      (∀ f', Write f Q Mv.normMB_m597A f' → ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some)).length),
          BC.Subtype D Δ.toBC Γh Ι f'.toBC
            (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some))[k]) →
      Env.DrChainG2_m595A D Δ Γh Mv r PM CM Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ) (.field k :: Q) []
        ((T, j, Pa) :: hs) (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)

namespace Env.DrChainG2_m595A

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {Mv : Value} {r : Option Lifetime}
  {PM CM : BC.Ty}

/-- **The shape of a level** (the twin of `Env.DrChainG_m585.shape`): an ACT level (component
    re-chosen at a multi-hop location behind its header's `loan`) or a FOLD level (re-headed at a type
    argument, multi-hop inside it); its stale image a mutable-borrow type with a node step to `t_M`,
    compatible with it; the hops covariant and non-call. -/
theorem shape {Ι : BC.LftSet} {V V' : Value} {PV : PathElems} {LV : BC.PathElems}
    {hsV : BC.Hops_m595A} {uV : BC.Ty}
    (h : Env.DrChainG2_m595A D Δ Γh Mv r PM CM Ι V V' PV LV hsV uV) :
    (∃ rV τmp τmc, uV = .mutBorrow (BC.LftVar.ofOpt rV) τmp τmc) ∧
    BC.NodeStep_m595A D Δ.toBC Γh uV (.mutBorrow (BC.LftVar.ofOpt r) PM CM) ∧
    BC.Compat D uV (.mutBorrow (BC.LftVar.ofOpt r) PM CM) ∧ BC.CovHs_m595A D hsV ∧
    ((∃ (σV : BC.Ty) (cV : Value) (P₀ : BC.PathElems) (τ' : BC.Ty) (PV₁ : PathElems),
        V.actStored = some σV ∧ V.childAt .loan = some cV ∧ LV = .loan :: P₀ ∧ PV = .loan :: PV₁ ∧
        BC.Ty.ReplLs_m595A V.comp_m571A P₀ hsV uV (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τ' ∧
        V' = V.setComp_m571A τ') ∨
      (∃ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty)
          (vs : List Value) (ηs : List Lifetime) (φ : Bool) (j : Nat) (τj τj' : BC.Ty)
          (Pa : BC.PathElems) (hs : BC.Hops_m595A) (k : Nat) (PV₁ : PathElems),
        V = .adt T n false (some (αs, θ)) τs vs ηs none φ ∧
        V' = .adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ ∧ LV = [] ∧
        hsV = (T, j, Pa) :: hs ∧ PV = .field k :: PV₁ ∧ τs[j]? = some τj ∧
        BC.Ty.ReplLs_m595A τj Pa hs uV (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τj')) := by
  cases h with
  | actLeaf hs hc _ hcg hn hcomp hrep =>
      exact ⟨⟨_, _, _, rfl⟩, hn, hcomp, hcg.covHsT,
        .inl ⟨_, _, _, _, _, hs, hc, rfl, rfl, hrep, rfl⟩⟩
  | actNode hs hc _ _ hcg hn hcomp hrep _ =>
      exact ⟨⟨_, _, _, rfl⟩, hn, hcomp, hcg.covHsT,
        .inl ⟨_, _, _, _, _, hs, hc, rfl, rfl, hrep, rfl⟩⟩
  | foldLeaf hj hrep hcov hn hcomp _ _ _ _ =>
      exact ⟨⟨_, _, _, rfl⟩, hn, hcomp, hcov,
        .inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, hj, hrep⟩⟩
  | foldNode hj hrep hcov hn hcomp _ _ _ _ _ =>
      exact ⟨⟨_, _, _, rfl⟩, hn, hcomp, hcov,
        .inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, hj, hrep⟩⟩
  | foldNorm hj hrep hcov hn hcomp _ _ _ _ =>
      exact ⟨⟨_, _, _, rfl⟩, hn, hcomp, hcov,
        .inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, hj, hrep⟩⟩

/-- **The view of a re-chosen level** is the replacement of the old view at the level's multi-hop
    location (the source side of the level above's two-sided rebuild). -/
theorem view {Ι : BC.LftSet} {V V' : Value} {PV : PathElems} {LV : BC.PathElems}
    {hsV : BC.Hops_m595A} {uV : BC.Ty}
    (h : Env.DrChainG2_m595A D Δ Γh Mv r PM CM Ι V V' PV LV hsV uV) :
    BC.Ty.ReplLs_m595A V.toBC LV hsV uV (.mutBorrow (BC.LftVar.ofOpt r) PM CM) V'.toBC := by
  obtain ⟨-, -, -, -, ⟨σV, cV, P₀, τ', PV₁, hs, -, rfl, -, hrep, rfl⟩ |
    ⟨T, n, αs, θ, τs, vs, ηs, φ, j, τj, τj', Pa, hs, k, PV₁, rfl, rfl, rfl, rfl, -, hj, hrep⟩⟩ :=
    h.shape
  · exact Value.replLs_toBC_m595A hs hrep
  · exact Value.foldArgView_m595A hj hrep

end Env.DrChainG2_m595A

/-- **The old generalised chain is a special case** (`Env.DrChainG_m585` ↦ `Env.DrChainG2_m595A`:
    one hop ↦ a one-element hop list, `CongrL_m585` ↦ `CongrLs_m595A`, `SLPathFP` ↦ `SLPathRX`, the
    NF-IMG premise ↦ the first disjunct of the node step). -/
theorem Env.DrChainG_m585.toG2_m595A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Mv : Value} {r : Option Lifetime} {PM CM : BC.Ty} {Ι : BC.LftSet} {V V' : Value}
    {PV : PathElems} {LV : BC.PathElems} {hop : BC.Hop_m585} {uV : BC.Ty}
    (h : Env.DrChainG_m585 D Δ Γh Mv r PM CM Ι V V' PV LV hop uV) :
    Env.DrChainG2_m595A D Δ Γh Mv r PM CM Ι V V' PV LV hop.toList uV := by
  induction h with
  | actLeaf hs hc hsP hcg hf hcomp hrep =>
      exact .actLeaf hs hc (.fp hsP) (.ofP (.ofX hcg)) hf.nodeStep_m595A hcomp (.x hrep)
  | actNode hs hc hSY hrY heq hcg hf hcomp hrep _ ih =>
      exact .actNode hs hc hSY hrY ((BC.CongrLs_m595A.ofL hcg).castPs heq) hf.nodeStep_m595A hcomp
        (.ofL hrep) ih
  | foldLeaf hj hrep hcov hf hcomp hfk hsQ hrM hdat =>
      exact .foldLeaf hj (.x hrep) hcov.toHs_m595A hf.nodeStep_m595A hcomp hfk hsQ hrM hdat
  | foldNode hj hrep hcov hf hcomp hfk hP hrY hacc _ ih =>
      exact .foldNode hj (.x hrep) hcov.toHs_m595A hf.nodeStep_m595A hcomp hfk hP hrY hacc ih

/-- **The re-check of the next level at a `DrChainG2` ACT node** (round m595A; the premise
    `∀ c', Write cX SY Y' c' → c' ≤ σ'` of w2's DR-RUN-J `actNode`): from the node's decomposition
    through the next level's view (`Env.DrChainG2_m595A.view`), both leaves `t_M`. -/
theorem Env.DrChainG2_m595A.actNodeRecheck_m595A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γh : BC.LftCtx} {Mv : Value} {r : Option Lifetime} {PM CM : BC.Ty} {Ι Ι' Β : BC.LftSet}
    {cX Y Y' : Value} {σX σ' uY : BC.Ty} {SY PY : PathElems} {SY' Pt LY : BC.PathElems}
    {hs hsY : BC.Hops_m595A} {uX : BC.Ty}
    (hSY : cX.SLPathRX_m585 SY SY') (hrY : Read cX SY Y)
    (hcg : BC.CongrLs_m595A D Δ.toBC Γh Ι cX.toBC σX (SY' ++ LY) Pt hsY hs uY uX Β)
    (hcomp : BC.Compat D uX (.mutBorrow (BC.LftVar.ofOpt r) PM CM))
    (hrepσ : BC.Ty.ReplLs_m595A σX Pt hs uX (.mutBorrow (BC.LftVar.ofOpt r) PM CM) σ')
    (hch : Env.DrChainG2_m595A D Δ Γh Mv r PM CM Ι' Y Y' PY LY hsY uY)
    (htwf : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC) :
    ∀ c', Write cX SY Y' c' → BC.SubtypeTF D Δ.toBC Γh Ι c'.toBC σ' :=
  hSY.recheck_m595A hrY hcg hch.view hrepσ htwf htwf hch.shape.2.2.1 hcomp (.refl rfl)

/-- **P-RELAX's header data at a `DrChainG2` FOLD level** (round m595A; w2's DR-RUN-J FOLD premise):
    the argument `j` raised at the multi-hop location `(Pa, hs)` by a node step that holds at every
    index. -/
theorem Env.drG2FoldData_m595A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {Α : BC.LftSet}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    {ηs : List Lifetime} {j : Nat} {τj τj' uK w : BC.Ty} {Pa : BC.PathElems} {hs : BC.Hops_m595A}
    (hT : D.HasTypeDecl T T_d) (hj : τs[j]? = some τj)
    (hrep : BC.Ty.ReplLs_m595A τj Pa hs uK w τj') (hcov : BC.CovHs_m595A D ((T, j, Pa) :: hs))
    (hstep : ∀ Α, BC.SubtypeTF D Δ.toBC Γh Α uK w) (hτwf : ∀ v ∈ τs, v.WellFormed D Δ.toBC)
    (hww : w.WellFormed D Δ.toBC) (hcomp : BC.Compat D uK w) :
    Env.RelaxHeaderData D Δ Γh Α T T_d n αs αs τs (τs.set j τj') ηs ∧
      τj'.WellFormed D Δ.toBC ∧ BC.Compat D τj τj' := by
  have hτj : τj.WellFormed D Δ.toBC := hτwf _ (List.mem_of_getElem? hj)
  obtain ⟨hτ'wf, hcc⟩ := hrep.wf hτj hww hcomp
  obtain ⟨hc1, hc2⟩ := hcov (T, j, Pa) List.mem_cons_self T_d hT
  have hsub := hrep.subAny hτj (fun h hh => hcov h (List.mem_cons_of_mem _ hh)) hww hcomp hstep ∅
  exact ⟨Env.relaxArgDataX_m595A hj hc1 hc2 hsub hcc hτwf hτ'wf, hτ'wf, hcc⟩

/-! ## Round m607A: the EXIT twin of the generalised chain (G2 on the exit side)

`reports/bc3-wA-m607.md`. The exit runs a `Env.DrChainG2_m595A` chain by its own cascade kinds
(`ExitLive.lean`, block "Round m571A / m607A"): an ACT level in an activated container is kind 15 /
kind 9, a FOLD level there kind 13 (ActNRAISE); in a FOLD-FIELD container an activated reserved
borrow is kind 14 (ActLOWER-B), a fold kind 6 (NRAISE), and an activated reserved LOAN kind 4
(`Env.ActLowerStep`), whose new future must keep the erased shape of the old one. The NORM
terminals (ActNORM, NORM at depth) need the subject's FULL form (m599B: `hform` is necessary at the
exit). `Env.DrChainX_m607A` is `Env.DrChainG2_m595A` with these two exit conditions (a container
flag `fld` carries the first); it embeds into `Env.DrChainG2_m595A` (`toG2_m607A`). -/

/-- Proof-only (round m607A): **the exit's generalised DR-RUN chain** — `Env.DrChainG2_m595A`'s
    levels, indexed by `fld` (the level's container is a FOLD FIELD), with two exit conditions:
    an ACT level that is an activated reserved LOAN in a fold field keeps the erased shape of its
    future (`Env.ActLowerStep`'s clause), and the `foldNorm` terminal holds the subject's full
    form (the exit's NORM keeps FKS v2 only with it). -/
inductive Env.DrChainX_m607A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Mv : Value)
    (r : Option Lifetime) (PM CM : BC.Ty) :
    Bool → BC.LftSet → Value → Value → PathElems → BC.PathElems → BC.Hops_m595A → BC.Ty → Prop
  | actLeaf {fld : Bool} {Ι Β : BC.LftSet} {X cX : Value} {σX τ' : BC.Ty} {PX : PathElems}
      {PX' P₀ : BC.PathElems} {hs : BC.Hops_m595A} {rX : Option Lifetime} {τmp τmc : BC.Ty} :
      X.actStored = some σX → X.childAt .loan = some cX →
      cX.SLPathRX_m585 PX PX' →
      BC.CongrLs_m595A D Δ.toBC Γh Ι cX.toBC σX PX' (X.compStep_m571A :: P₀) [] hs Mv.toBC
        (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) Β →
      BC.NodeStep_m595A D Δ.toBC Γh (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      BC.Ty.ReplLs_m595A X.comp_m571A P₀ hs (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τ' →
      (fld = true → ∀ a τ_p τ_c β τ_f c, X = .activatedResLoan a τ_p τ_c β τ_f c →
        τ'.eraseLifetimes = τ_f.eraseLifetimes) →
      Env.DrChainX_m607A D Δ Γh Mv r PM CM fld Ι X (X.setComp_m571A τ') (.loan :: PX)
        (.loan :: P₀) hs (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
  | actNode {fld : Bool} {Ι Β : BC.LftSet} {X cX Y Y' : Value} {σX τ' uY : BC.Ty}
      {SY PY : PathElems} {SY' P₀ LY : BC.PathElems} {hs hsY : BC.Hops_m595A}
      {rX : Option Lifetime} {τmp τmc : BC.Ty} :
      X.actStored = some σX → X.childAt .loan = some cX →
      cX.SLPathRX_m585 SY SY' → Read cX SY Y →
      BC.CongrLs_m595A D Δ.toBC Γh Ι cX.toBC σX (SY' ++ LY) (X.compStep_m571A :: P₀) hsY hs uY
        (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) Β →
      BC.NodeStep_m595A D Δ.toBC Γh (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      BC.Ty.ReplLs_m595A X.comp_m571A P₀ hs (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τ' →
      (fld = true → ∀ a τ_p τ_c β τ_f c, X = .activatedResLoan a τ_p τ_c β τ_f c →
        τ'.eraseLifetimes = τ_f.eraseLifetimes) →
      Env.DrChainX_m607A D Δ Γh Mv r PM CM false (Value.alphaAt Γh Ι cX SY) Y Y' PY LY hsY uY →
      Env.DrChainX_m607A D Δ Γh Mv r PM CM fld Ι X (X.setComp_m571A τ') (.loan :: (SY ++ PY))
        (.loan :: P₀) hs (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
  | foldLeaf {fld : Bool} {Ι Α' : BC.LftSet} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {φ : Bool} {j k : Nat} {τj τj' : BC.Ty} {Pa : BC.PathElems}
      {hs : BC.Hops_m595A} {rK : Option Lifetime} {τmp τmc : BC.Ty} {f : Value} {Q : PathElems}
      {Q' : BC.PathElems} :
      τs[j]? = some τj → BC.Ty.ReplLs_m595A τj Pa hs (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τj' →
      BC.CovHs_m595A D ((T, j, Pa) :: hs) →
      BC.NodeStep_m595A D Δ.toBC Γh (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      vs[k]? = some f → f.SLPathFP Q Q' → Read f Q Mv →
      (∀ T_d, D.HasTypeDecl T T_d →
        ∃ hk' : k < (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some)).length,
          BC.SubtypeTF.DescTgt_m186B D Δ.toBC
            (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some))[k]
            (.mutBorrow (BC.LftVar.ofOpt r) PM CM) ∧
          (∀ w' σ', BC.Ty.LoanReplaceFP f.toBC Q' Mv.toBC w' σ' →
            BC.SubtypeTF D Δ.toBC Γh Α' w' (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
            BC.SubtypeTF D Δ.toBC Γh Ι σ'
              (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some))[k]) ∧
          BC.Forgettable D Δ.toBC Γh Α' false Mv.toBC ∧
          BC.Compat D Mv.toBC (.mutBorrow (BC.LftVar.ofOpt r) PM CM)) →
      Env.DrChainX_m607A D Δ Γh Mv r PM CM fld Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ) (.field k :: Q) []
        ((T, j, Pa) :: hs) (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
  | foldNode {fld : Bool} {Ι : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)}
      {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {j k : Nat}
      {τj τj' uY : BC.Ty} {Pa LY : BC.PathElems} {hs hsY : BC.Hops_m595A} {rK : Option Lifetime}
      {τmp τmc : BC.Ty} {f Y Y' : Value} {P PY : PathElems} :
      τs[j]? = some τj → BC.Ty.ReplLs_m595A τj Pa hs (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τj' →
      BC.CovHs_m595A D ((T, j, Pa) :: hs) →
      BC.NodeStep_m595A D Δ.toBC Γh (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      vs[k]? = some f → f.LoanSpineAlong false P → Read f P Y →
      (∀ f', Write f P Y' f' → ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some)).length),
          BC.Subtype D Δ.toBC Γh Ι f'.toBC
            (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some))[k]) →
      Env.DrChainX_m607A D Δ Γh Mv r PM CM true (Value.alphaAt Γh Ι f P) Y Y' PY LY hsY uY →
      Env.DrChainX_m607A D Δ Γh Mv r PM CM fld Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ) (.field k :: (P ++ PY)) []
        ((T, j, Pa) :: hs) (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
  | foldNorm {fld : Bool} {Ι : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)}
      {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {j k : Nat}
      {τj τj' : BC.Ty} {Pa : BC.PathElems} {hs : BC.Hops_m595A} {rK : Option Lifetime}
      {τmp τmc : BC.Ty} {f : Value} {Q : PathElems} :
      τs[j]? = some τj → BC.Ty.ReplLs_m595A τj Pa hs (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τj' →
      BC.CovHs_m595A D ((T, j, Pa) :: hs) →
      BC.NodeStep_m595A D Δ.toBC Γh (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      BC.Compat D (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc) (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      vs[k]? = some f → f.LoanSpineAlong false Q → Read f Q Mv →
      (∀ f', Write f Q Mv.normMB_m597A f' → ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some)).length),
          BC.Subtype D Δ.toBC Γh Ι f'.toBC
            (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some))[k]) →
      (∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        Mv = .mutBorrow ℓ α₀ α τ_p_0 τ_p w → BC.Subtype D Δ.toBC Γh ∅ w.toBC τ_p) →
      Env.DrChainX_m607A D Δ Γh Mv r PM CM fld Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.adt T n false (some (αs, θ)) (τs.set j τj') vs ηs none φ) (.field k :: Q) []
        ((T, j, Pa) :: hs) (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)

/-- **The exit chain is a generalised chain** (the two exit conditions forgotten). -/
theorem Env.DrChainX_m607A.toG2_m607A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Mv : Value} {r : Option Lifetime} {PM CM : BC.Ty} {fld : Bool} {Ι : BC.LftSet} {V V' : Value}
    {PV : PathElems} {LV : BC.PathElems} {hsV : BC.Hops_m595A} {uV : BC.Ty}
    (h : Env.DrChainX_m607A D Δ Γh Mv r PM CM fld Ι V V' PV LV hsV uV) :
    Env.DrChainG2_m595A D Δ Γh Mv r PM CM Ι V V' PV LV hsV uV := by
  induction h with
  | actLeaf hs hc hsP hcg hn hcomp hrep _ => exact .actLeaf hs hc hsP hcg hn hcomp hrep
  | actNode hs hc hSY hrY hcg hn hcomp hrep _ _ ih =>
      exact .actNode hs hc hSY hrY hcg hn hcomp hrep ih
  | foldLeaf hj hrep hcov hn hcomp hfk hsQ hrM hdat =>
      exact .foldLeaf hj hrep hcov hn hcomp hfk hsQ hrM hdat
  | foldNode hj hrep hcov hn hcomp hfk hP hrY hacc _ ih =>
      exact .foldNode hj hrep hcov hn hcomp hfk hP hrY hacc ih
  | foldNorm hj hrep hcov hn hcomp hfk hQ hrM hnorm _ =>
      exact .foldNorm hj hrep hcov hn hcomp hfk hQ hrM hnorm

/-- **The ARL condition of a level** (the exit chain's first condition, read at the level): an ACT
    level that is an activated reserved loan in a fold field keeps its future's erased shape. -/
theorem Env.DrChainX_m607A.arlErase_m607A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Mv : Value} {r : Option Lifetime} {PM CM : BC.Ty} {Ι : BC.LftSet} {V V' : Value}
    {PV : PathElems} {LV : BC.PathElems} {hsV : BC.Hops_m595A} {uV : BC.Ty}
    (h : Env.DrChainX_m607A D Δ Γh Mv r PM CM true Ι V V' PV LV hsV uV) :
    ∀ a τ_p τ_c β τ_f c τ', V = .activatedResLoan a τ_p τ_c β τ_f c → V' = V.setComp_m571A τ' →
      τ'.eraseLifetimes = τ_f.eraseLifetimes := by
  intro a τ_p τ_c β τ_f c τ'' hV hV'
  cases h with
  | actLeaf _ _ _ _ _ _ _ he =>
      subst hV
      simp only [Value.setComp_m571A, Value.activatedResLoan.injEq] at hV'
      obtain ⟨-, -, -, -, rfl, -⟩ := hV'
      exact he rfl _ _ _ _ _ _ rfl
  | actNode _ _ _ _ _ _ _ _ he _ =>
      subst hV
      simp only [Value.setComp_m571A, Value.activatedResLoan.injEq] at hV'
      obtain ⟨-, -, -, -, rfl, -⟩ := hV'
      exact he rfl _ _ _ _ _ _ rfl
  | foldLeaf => cases hV
  | foldNode => cases hV
  | foldNorm => cases hV

/-- Proof-only (round m607A): **the exit's DR-RUN datum at the activated chain walk's reach
    point** (the G2 twin of `Env.DrRunD_m571A`) — the node `X` reached at the path `S` of the GOOD
    activated node's content `c` (the node read at `Q`), the subject `MB(ℓ, α₀, a, τ_p_0, τ_p, w)` at
    the path `T` below `X`: an exit chain `Env.DrChainX_m607A` from `X` (ACT / FOLD levels, live
    reservations crossed, multi-hop locations, two-path decompositions, node steps) with a
    mutable-borrow image `t_M = &r mut (PM | CM)` well formed, valid, naming lifetimes of `X`'s image
    `t`, its region below the view `a` or dead; the subject forgettable (⊥-wrap terminal) or its
    normed form below `t_M` at `∅` with its FULL form (NORM terminal); and the container's image
    accepting the re-chosen `X'` at the descent index `Α'`. -/
def Env.DrRunDX_m607A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q : PathElems) (c : Value) (S : PathElems) (X : Value) (T : PathElems) (ℓ : LoanId)
    (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (t : BC.Ty) (Α' : BC.LftSet) : Prop :=
  ∃ (r : Option Lifetime) (PM CM : BC.Ty) (X' : Value) (LX : BC.PathElems)
    (hsX : BC.Hops_m595A) (uX : BC.Ty),
    Env.DrChainX_m607A D Δ (Env.hctx Γ Ω) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) r PM CM false
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c S) X X' T LX hsX uX ∧
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC ∧
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).ValidLifetimes (Env.hctx Γ Ω) ∧
    (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).lifetimes ⊆ t.lifetimes ∧
    (BC.LftLe (Env.hctx Γ Ω) r (some a) ∨ BC.LftDead (Env.hctx Γ Ω) r) ∧
    ((∃ Α₁, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₁ false
        (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC) ∨
      (BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC
          (.mutBorrow (BC.LftVar.ofOpt r) PM CM) ∧
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p)) ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' X'.toBC t

/-- Proof-only (round m607A): **what the exit's G2 DR-RUN leaves at the reach point** — at the
    violator's view `a`, no exit datum `Env.DrRunDX_m607A` (so: no exit chain from `X` down to `M`
    whose levels' stored typings / fold headers decompose congruently — peels, activation, live
    reservations and covariant non-call hops allowed — with node steps into one `t_M`; or an
    activated reserved loan in a fold field whose re-choice changes the erased shape of its future;
    or neither `M` forgettable nor (normed `M` below `t_M` at `∅` and `M`'s full form); or no such
    `t_M` accepted by the container at the descent index with its region below the view or dead). -/
def Env.DrRunLeftX_m607A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (π : Path) (Q : PathElems) (c : Value) (S : PathElems) (X : Value) (T : PathElems) (ℓ : LoanId)
    (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (t : BC.Ty) (Α' : BC.LftSet) : Prop :=
  ∀ a, Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    ¬ Env.DrRunDX_m607A D Δ Γ Ω root Q c S X T ℓ α₀ a τ_p_0 τ_p w t Α'

end BorrowCheck.LLBCA

end
