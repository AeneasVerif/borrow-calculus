/-
  BorrowCheck.BC.Proofs.Transitivity — transitivity of subtyping, and
  backward preservation of forgettability.

  These live in their own module because their ADT cases need
  `SharedSubtype.substDeclTrans` from `BC.Proofs.VarianceTransport`, which in
  turn needs `WfVariance.substDeclShared` from `BC.Proofs.Variance` — and
  `Variance.lean` imports `BC.Proofs.Subtyping`, where the rest of the subtyping
  theory lives.  Splitting them out is what breaks that cycle.

  Transitivity of *shared* subtyping is proved upstream, in
  `BC.Proofs.SharedTransitivity`.

  `Subtype.trans` is now proved outright, by `Subtype.transOfCompose` from
  `BC.Proofs.Transitivity.SubtypeTCompose`: the `SubtypeT` construction composes
  a chain of derivations under the `DerivSkel` measure, so the two declarations
  below are no longer mutually recursive and `Subtype.trans` carries no
  termination obligation at all.

  `Forgettable.of_subtype`'s recursion is structural in the **subtyping
  derivation**, not in the values compared: `Subtype-Adt-Struct` grows a term
  covariantly by unfolding a structure and `Subtype-Cons-Adt` grows it
  contravariantly by introducing a constructor, so neither side of the
  comparison shrinks — and §58.2 of `reports/report-nodes-gate-agent.md` exhibits
  a declaration for which `sizeOf a + sizeOf b` is *arithmetically false* at both
  rules.  No measure on the `Prop` derivation can see the descent either:
  `Subtype` admits no large elimination and proof irrelevance makes every
  admissible measure a function of `(D, Δ, Γ, inside, a, b)` alone.  So the proof
  runs on `SubtypeT`, the `Type`-valued mirror the transitivity construction
  already provides, where `SubtypeT.size` *is* readable; `Subtype.nonemptyT`
  supplies the mirror and `Forgettable.ofSubtypeTStep` carries the case analysis,
  with its own recursive call passed in as a parameter so that the fixpoint is an
  ordinary structural recursion on a `Nat` fuel.
-/
import BorrowCheck.BC.Proofs.Substitution
/- The transitivity construction: the `Type`-valued mirrors of the judgements,
   the termination measure, and the composition that uses it.  `Subtype.trans`
   below is the theorem they exist to prove, so it imports the whole group. -/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeT
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTVariance
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTGen
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTMeasure
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTNodes
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTRoots
import BorrowCheck.BC.Proofs.Transitivity.GenNodes
import BorrowCheck.BC.Proofs.Transitivity.Step.Normalise
import BorrowCheck.BC.Proofs.Transitivity.Step.Shapes
import BorrowCheck.BC.Proofs.Transitivity.Step.Forget
import BorrowCheck.BC.Proofs.Transitivity.Step.Adt
import BorrowCheck.BC.Proofs.Transitivity.Step.Loans
import BorrowCheck.BC.Proofs.Transitivity.Step.Fields
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTRooted
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTReachable
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub
import BorrowCheck.BC.Proofs.Transitivity.InvSplit
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTTrans
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTWitness
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTGhost
import BorrowCheck.BC.Proofs.Transitivity.ForgetBlock
-- ⭐⭐ **THE PROMOTION EDGE (lanePromote).**  This single import is what moves
-- the coverage machinery — `Scratch/Assembly.lean` and the 26 `Scratch/`
-- modules of its import closure — **into the shipped `BC` closure**, so that a
-- proof of coverage can discharge `composeFuel`'s `sorry` at all.  Before it,
-- `Assembly.globalCoverageA` was invisible to `lake build BC` and could not be
-- cited from here no matter what it proved.
--
-- ⚠ **The files deliberately stay under `Scratch/` and stay registered in
-- `Scratch.lean`.**  Library membership in Lake is decided by the import graph,
-- not by directory, so nothing needs to move; and because the aggregator entry
-- is kept, every promoted module is now checked by `lake build BC` **and**
-- `lake build Scratch`.  That is strictly MORE checking than before — the
-- failure mode the `lakefile.lean` docstring memorialises (a `Scratch/` module
-- silently stopping being a standing test) is the *opposite* operation, moving
-- a file out.  ⛔ Do not "tidy up" by deleting the aggregator entries.
--
-- ⚠ **Every `sorry` was left behind, deliberately.**  Of 1690 declarations in
-- the 27 promoted modules exactly ten were `sorryAx`-tainted, all in
-- `Scratch/GlobalCoverage.lean`, all leaves with zero consumers anywhere in
-- `lean/BorrowCheck`; they now live in `Scratch/GlobalCoverageHoles.lean`,
-- which is **not** imported from here and must never be.
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Assembly

namespace BorrowCheck.BC

/-- Subtyping is transitive.

The proof is `Subtype.transOfCompose`
(`BC.Proofs.Transitivity.SubtypeTCompose`): the `SubtypeT` construction
composes a whole *chain* of derivations under the `DerivSkel` measure, and this
statement is its two-element instance. -/
theorem Subtype.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (hD : D.WellFormed) (hw₀ : v₀.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ v₀ v₁) (h₁ : Subtype D Δ Γ v₁ v₂) : Subtype D Δ Γ v₀ v₂ :=
  Subtype.transOfCompose hD hw₀ h₀ h₁

/-! ## Reading a variance-indexed comparison on the `Type` side

`Forgettable.of_subtype`'s two `Subtype-Adt` cases descend into the header's
type-argument premises, which are variance-indexed.  On the `Prop` side that is
`SubtypeV.of_le` followed by `SubtypeV.out_cov`; here the two steps are **fused**
into one extractor, because what orders the recursion below is the *size* of the
extracted derivation and a fused extractor makes that bound a one-liner. -/

/-- A `SubtypeVT` at a covariantly-or-invariantly declared position, read
    covariantly.  The `Type`-valued mirror of `SubtypeV.of_le` composed with
    `SubtypeV.out_cov`. -/
def SubtypeVT.outCovOfLe {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    {p : Variance} → {τ τ' : Value} → Variance.covariant ≤ p →
    SubtypeVT D Δ Γ p τ τ' → SubtypeT D Δ Γ τ τ'
  | _, _, _, _, .covariant h => h
  | _, _, _, hp, .contravariant _ => absurd hp (by simp [LE.le, Variance.Le])
  | _, _, _, _, .invariant h _ => h

/-- A `SubtypeVT` at a contravariantly-or-invariantly declared position, read
    contravariantly.  The mirror of `SubtypeV.of_le` composed with
    `SubtypeV.out_contra`. -/
def SubtypeVT.outContraOfLe {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    {p : Variance} → {τ τ' : Value} → Variance.contravariant ≤ p →
    SubtypeVT D Δ Γ p τ τ' → SubtypeT D Δ Γ τ' τ
  | _, _, _, hp, .covariant _ => absurd hp (by simp [LE.le, Variance.Le])
  | _, _, _, _, .contravariant h => h
  | _, _, _, _, .invariant _ h' => h'

/-- The covariant reading is a **strictly smaller** derivation than the
    variance-indexed one it came from.  This is what pays for the descent into an
    ADT header's type arguments. -/
theorem SubtypeVT.size_outCovOfLe {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    {p : Variance} → {τ τ' : Value} → (hp : Variance.covariant ≤ p) →
    (h : SubtypeVT D Δ Γ p τ τ') → (SubtypeVT.outCovOfLe hp h).size < h.size
  | _, _, _, _, .covariant h => by
      simp only [SubtypeVT.outCovOfLe, SubtypeVT.size]
      omega
  | _, _, _, hp, .contravariant _ => absurd hp (by simp [LE.le, Variance.Le])
  | _, _, _, _, .invariant h h' => by
      simp only [SubtypeVT.outCovOfLe, SubtypeVT.size]
      omega

/-- The contravariant reading is likewise strictly smaller. -/
theorem SubtypeVT.size_outContraOfLe {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    {p : Variance} → {τ τ' : Value} → (hp : Variance.contravariant ≤ p) →
    (h : SubtypeVT D Δ Γ p τ τ') → (SubtypeVT.outContraOfLe hp h).size < h.size
  | _, _, _, hp, .covariant _ => absurd hp (by simp [LE.le, Variance.Le])
  | _, _, _, _, .contravariant h => by
      simp only [SubtypeVT.outContraOfLe, SubtypeVT.size]
      omega
  | _, _, _, _, .invariant h h' => by
      simp only [SubtypeVT.outContraOfLe, SubtypeVT.size]
      omega

set_option maxHeartbeats 2000000 in
/-- **Forgettability is preserved backwards along subtyping**, on a `Type`-valued
derivation.

This is the real content of `Forgettable.of_subtype` below; only the *shape* of
the subtyping argument differs, and that difference is the whole point.

`Forgettable.of_subtype`'s recursion is structural in the **subtyping
derivation**: in every one of its sixteen recursive calls the derivation handed
down is a premise of the one taken apart, modulo `mono` and the variance
extractors above, all of which are size-preserving or size-decreasing.  But that
descent is invisible to a `Prop`-level measure: `Subtype` is an inductive `Prop`
with several constructors, so it admits no large elimination, and proof
irrelevance makes every admissible `termination_by` a function of
`(D, Δ, Γ, inside, a, b)` alone.  §58.2 of `reports/report-nodes-gate-agent.md`
exhibits a declaration and a value for which `sizeOf a + sizeOf b` is then
*arithmetically false* at `Subtype-Cons-Adt` and `Subtype-Adt-Struct`: a declared
field type may use a type parameter any number of times, so substituting into it
grows the compared value without bound.

Taking the derivation in `Type` removes the obstruction outright.  `SubtypeT` is
the `Type`-valued mirror `BC.Proofs.Transitivity.SubtypeT` already builds for
`Subtype.trans`, `SubtypeT.size` counts its rule applications, and
`termination_by h.size` then sees exactly the descent the recursion performs —
including at the two ADT-unfolding rules, where the field premise `hfields k hk`
is a direct child of the rule being consumed.  Erasing back to `Prop` is
`Subtype.nonemptyT`, which is how `Forgettable.of_subtype` is stated in terms of
this. -/
theorem Forgettable.ofSubtypeTStep {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (n : Nat)
    (ih : ∀ {Γ : LftCtx} {inside : Bool} {a b : Value}, a.WellFormed D Δ →
      (h : SubtypeT D Δ Γ a b) → h.size < n →
      Forgettable D Δ Γ inside b → Forgettable D Δ Γ inside a)
    {Γ : LftCtx} {inside : Bool} {a b : Value} (hwa : a.WellFormed D Δ)
    (h : SubtypeT D Δ Γ a b) (hn : h.size < n + 1)
    (hb : Forgettable D Δ Γ inside b) :
    Forgettable D Δ Γ inside a := by
  have hwb : b.WellFormed D Δ := (h.toProp.wellFormed_iff hD).mp hwa
  cases h with
  | refl he =>
      subst he
      exact hb
  | mutBorrowDeadRight _ _ hsource _ _ => exact hsource.toProp.change_indices
  | shrBorrowDeadRight _ _ hsource _ => exact hsource.toProp.change_indices
  | bot ha _ hforget _ =>
      subst ha
      exact hforget.toProp.change_indices
  | mutBorrow ha hb' hle hp hc =>
      rename_i α₀ _ _ _ _ _
      subst ha
      subst hb'
      obtain ⟨_, _, hwc⟩ := Value.WellFormed.mutBorrow_iff.mp hwa
      cases hb with
      | mutBorrow hb' hpc hcurrent =>
          injection hb'
          subst_vars
          have hc' := hc.toProp.mono (Ctx.Le.kill_self Γ α₀)
          have hpc' := hpc.mono (Ctx.Le.kill_le hle)
          have hp' := hp.toProp.mono (Ctx.Le.kill_self Γ α₀)
          exact .mutBorrow rfl
            (Subtype.trans hD hwc (Subtype.trans hD hwc hc' hpc') hp')
            (ih hwc hc (by simp only [SubtypeT.size] at hn; omega) hcurrent)
      | mutBorrowEndable hb' hpc =>
          injection hb'
          subst_vars
          exact .mutBorrowEndable rfl
            (Subtype.trans hD hwc (Subtype.trans hD hwc hc.toProp hpc) hp.toProp)
      | _ => simp_all
  | shrBorrow ha hb' hle hshared =>
      subst ha
      subst hb'
      cases hb with
      | shrBorrow hb' =>
          injection hb'
          exact .shrBorrow rfl
      | _ => simp_all
  | mutLoan ha hb' hle hinner =>
      subst ha
      subst hb'
      have hwi := Value.WellFormed.mutLoan_iff.mp hwa
      cases hb with
      | mutLoan hb' hforget hallow =>
          injection hb'
          subst_vars
          exact .mutLoan rfl
            (ih hwi hinner (by simp only [SubtypeT.size] at hn; omega) hforget)
            (hallow.imp_right fun hdead => LftDead.leDead hdead hle)
      | _ => simp_all
  | shrLoan ha hb' hle hinner =>
      subst ha
      subst hb'
      have hwi := Value.WellFormed.shrLoan_iff.mp hwa
      cases hb with
      | shrLoan hb' hforget hallow =>
          injection hb'
          subst_vars
          exact .shrLoan rfl
            (ih hwi hinner (by simp only [SubtypeT.size] at hn; omega) hforget)
            (hallow.imp_right fun hdead => LftDead.leDead hdead hle)
      | _ => simp_all
  | box ha hb' hinner =>
      subst ha
      subst hb'
      have hwi := Value.WellFormed.box_iff.mp hwa
      cases hb with
      | box hb' hforget =>
          injection hb'
          subst_vars
          exact .box rfl
            (ih hwi hinner (by simp only [SubtypeT.size] at hn; omega) hforget)
      | _ => simp_all
  | tuple ha hb' hlen htail =>
      rename_i as bs
      subst ha
      subst hb'
      have hwi := Value.WellFormed.tuple_iff.mp hwa
      cases hb with
      | tuple hb' hforget =>
          injection hb' with hlist
          subst hlist
          exact .tuple rfl (fun i hi =>
            ih (hwi as[i] (List.getElem_mem hi)) (htail i hi)
              (by
                have hsum := le_sumUpTo (fun i hi => (htail i hi).size) i hi
                simp only [SubtypeT.size] at hn
                omega)
              (hforget i (by grind)))
      | _ => simp_all
  | mutLoanDeadLeft ha hb' hdead hinner =>
      subst ha
      subst hb'
      have hwi := Value.WellFormed.mutLoan_iff.mp hwa
      exact .mutLoan rfl
        (ih hwi hinner (by simp only [SubtypeT.size] at hn; omega) hb)
        (loanAllowed_of_dead inside hdead)
  | shrLoanDeadLeft ha hb' hdead hinner =>
      subst ha
      subst hb'
      have hwi := Value.WellFormed.shrLoan_iff.mp hwa
      exact .shrLoan rfl
        (ih hwi hinner (by simp only [SubtypeT.size] at hn; omega) hb)
        (loanAllowed_of_dead inside hdead)
  | mutLoanRight ha hb' hinner hsource =>
      subst ha
      subst hb'
      cases hb with
      | mutLoan hb' hforget hallow =>
          injection hb'
          subst_vars
          rcases hallow with rfl | hdead
          · exact hsource.toProp
          · refine ih hwa (hinner.mono (Ctx.Le.kill_dead hdead)) ?_ hforget
            simp only [SubtypeT.size_mono]
            simp only [SubtypeT.size] at hn
            omega
      | _ => simp_all
  | mutLoanSame ha hb' hinner =>
      subst ha
      subst hb'
      cases hb with
      | mutLoan hb' hforget _ =>
          injection hb'
          subst_vars
          exact ih hwa hinner (by simp only [SubtypeT.size] at hn; omega) hforget
      | _ => simp_all
  | shrLoanRight ha hb' hinner =>
      subst ha
      subst hb'
      cases hb with
      | shrLoan hb' hforget _ =>
          injection hb'
          subst_vars
          exact ih hwa hinner (by simp only [SubtypeT.size] at hn; omega) hforget
      | _ => simp_all
  | adt ha hb' hlenα hα hlenτ hτ =>
      rename_i T αs αs' τs τs'
      subst ha
      subst hb'
      obtain ⟨hndl, hndt⟩ := hD.lookup_nodup T
      obtain ⟨⟨_, hlenαd, hlenτd⟩, hwτs⟩ := Value.WellFormed.adt_iff.mp hwa
      obtain ⟨⟨_, _, hlenτd'⟩, hwτs'⟩ := Value.WellFormed.adt_iff.mp hwb
      cases hb with
      | adt hb2 _ _ hforget hinside hent hfg =>
          injection hb2 with hT hα2 hτ2
          subst hT
          subst hα2
          subst hτ2
          refine .adt rfl hlenαd hlenτd hforget hinside
            (AdtLftForgettable.ofComp hlenα hα hent) ?_
          intro j hj insj hvj
          /- `TypeDecl.WfForgettable` forbids contravariant forget-selected
             parameters, so the header premise at `j` can be read covariantly. -/
          have hcov : Variance.covariant ≤ (D.lookup T).tyVarVariance j := by
            have hne := hD.forget_var_ne_contravariant hforget (by omega) hvj
            cases hv : (D.lookup T).tyVarVariance j with
            | covariant => exact Variance.le_refl
            | contravariant => exact absurd hv hne
            | invariant => exact Variance.le_invariant
          refine ih (hwτs _ (List.getElem_mem hj))
            (SubtypeVT.outCovOfLe hcov (hτ j hj)) ?_ (hfg j (by omega) insj hvj)
          have hout := SubtypeVT.size_outCovOfLe hcov (hτ j hj)
          have hsum := le_sumUpTo (fun j hj => (hτ j hj).size) j hj
          simp only [SubtypeT.size] at hn
          omega
      | struct hb2 _ _ hone hτf2 hfg =>
          injection hb2 with hT hα2 hτ2
          subst hT
          subst hα2
          subst hτ2
          subst hτf2
          /- The target is forgettable through its *unfolded* fields, so the
             source's own unfolding has to be compared against it.  Both come
             from the same declared field types, at the two instantiations the
             `Subtype-Adt` header relates: `Forgettable.substDeclTrans` moves
             forgettability across that header. -/
          have hsubwf : SubstWfOk D (D.lookup T) Δ τs τs' :=
            ⟨hD, hlenτd, hlenτd', hwτs, hwτs',
              List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
                simp only [List.length_map] at h₀ h₁
                simp only [List.getElem_map]
                exact (hτ i h₀).toProp.toShape)⟩
          have hdr : SubstHdrT D Δ Γ (D.lookup T) αs αs' τs τs' :=
            SubstHdrT.ofPositional hD hndl hndt hsubwf hlenα hα hlenτ
              (fun j hj => (hτ j hj).toProp)
              (fun j hj hp _ _ hΓ' hs =>
                Subtype.trans hD ((hs.wellFormed_iff hD).mpr
                    (hwτs _ (List.getElem_mem hj)))
                  hs ((SubtypeVT.outCovOfLe hp (hτ j hj)).toProp.mono hΓ'))
              (fun j hj hp _ _ hΓ' hs =>
                Subtype.trans hD ((hs.wellFormed_iff hD).mpr
                    (hwτs' _ (List.getElem_mem (by omega))))
                  hs ((SubtypeVT.outContraOfLe hp (hτ j hj)).toProp.mono hΓ'))
              (fun j hj hp _ _ hΓ' hs =>
                Subtype.trans hD (hwτs _ (List.getElem_mem hj))
                  ((SubtypeVT.outCovOfLe hp (hτ j hj)).toProp.mono hΓ') hs)
              (fun j hj hp _ _ hΓ' hs =>
                Subtype.trans hD (hwτs' _ (List.getElem_mem (by omega)))
                  ((SubtypeVT.outContraOfLe hp (hτ j hj)).toProp.mono hΓ') hs)
              (fun j hj hp _ _ hΓ' hf =>
                ih (hwτs _ (List.getElem_mem hj))
                  ((SubtypeVT.outCovOfLe hp (hτ j hj)).mono hΓ')
                  (by
                    have hout := SubtypeVT.size_outCovOfLe hp (hτ j hj)
                    have hsum := le_sumUpTo (fun j hj => (hτ j hj).size) j hj
                    simp only [SubtypeT.size_mono]
                    simp only [SubtypeT.size] at hn
                    omega) hf)
              (fun j hj hp _ _ hΓ' hf =>
                ih (hwτs' _ (List.getElem_mem (by omega)))
                  ((SubtypeVT.outContraOfLe hp (hτ j hj)).mono hΓ')
                  (by
                    have hout := SubtypeVT.size_outContraOfLe hp (hτ j hj)
                    have hsum := le_sumUpTo (fun j hj => (hτ j hj).size) j hj
                    simp only [SubtypeT.size_mono]
                    simp only [SubtypeT.size] at hn
                    omega) hf)
          refine .struct rfl hlenαd hlenτd hone rfl ?_
          intro k hk
          have hk' : k < ((D.lookup T).ctor 0).fields.length := by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk
          have hf : WfDeclTy D false .covariant (D.lookup T)
              ((D.lookup T).ctor 0).fields[k] :=
            ⟨hD.ctor_wfVariance T 0 (List.getElem_mem hk'),
              hD.ctor_wellFormed T 0 (List.getElem_mem hk')⟩
          have hd := hfg k (by
            simpa only [TypeDecl.fieldTypes, List.length_map] using hk')
          simp only [TypeDecl.fieldTypes, List.getElem_map]
          refine (Forgettable.substDeclTrans hD hdr hd (Ctx.Le.refl Γ) hf).1
            Variance.le_refl ?_
          simp only [TypeDecl.fieldTypes, List.getElem_map]
      | _ => simp_all
  | cons ha hb' hhdr hlenυ hfields =>
      subst ha
      subst hb'
      obtain ⟨hwadt, _, hwυ⟩ := Value.WellFormed.cons_iff.mp hwa
      obtain ⟨⟨_, hlenα, hlenτ⟩, _⟩ := Value.WellFormed.adt_iff.mp hwadt
      cases hb with
      | cons hb2 _ _ hn' hlenυ' hfg =>
          injection hb2 with hT hn2 _ _ hυ
          subst hT
          subst hn2
          subst hυ
          exact .cons rfl hlenα hlenτ hn' (by omega) (fun k hk =>
            ih (hwυ _ (List.getElem_mem hk)) (hfields k hk)
              (by
                have hsum := le_sumUpTo (fun k hk => (hfields k hk).size) k hk
                simp only [SubtypeT.size] at hn
                omega)
              (hfg k (by omega)))
      | _ => simp_all
  | consAdt _s ha hb' hhdr hn' hτf hlenυ hfields =>
      rename_i T n αs αs' τs τs' υs _
      subst ha
      subst hb'
      subst hτf
      obtain ⟨hwadt, ⟨_, hlenf, _⟩, hwυ⟩ := Value.WellFormed.cons_iff.mp hwa
      obtain ⟨⟨_, hlenα, hlenτ⟩, _⟩ := Value.WellFormed.adt_iff.mp hwadt
      obtain ⟨⟨hmem', _, hlenτ'⟩, hwτs'⟩ := Value.WellFormed.adt_iff.mp hwb
      /- The target's forgettability hands down to the *declared* field types
         instantiated at the target's arguments; the source's fields are below
         those by `Subtype-Cons-Adt`'s premise. -/
      have hff : ∀ τ ∈ (D.lookup T).fieldTypes n αs' τs',
          Forgettable D Δ Γ inside τ := by
        cases hb with
        | adt hb2 _ _ hforget hinside hent hfg =>
            injection hb2 with hT hα hτ
            subst hT
            subst hα
            subst hτ
            intro τ hτmem
            exact (TypeDecl.fieldTypes_forgettable hD hmem' hforget hlenτ'.symm
              hwτs' hent hfg n hτmem).mono_inside hinside
        | struct hb2 _ _ hone hτf2 hfg =>
            injection hb2 with hT hα hτ
            subst hT
            subst hα
            subst hτ
            subst hτf2
            have hn0 : n = 0 := by omega
            subst hn0
            intro τ hτmem
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτmem
            exact hfg k hk
        | _ => simp_all
      refine .cons rfl hlenα hlenτ hn'
        (by simp only [TypeDecl.fieldTypes, List.length_map] at hlenf; omega) ?_
      intro k hk
      refine ih (hwυ _ (List.getElem_mem hk)) (hfields k hk) ?_
        (hff _ (List.getElem_mem (by omega)))
      have hsum := le_sumUpTo (fun k hk => (hfields k hk).size) k hk
      simp only [SubtypeT.size] at hn
      omega
  | adtStruct _s ha hb' hone hhdr hτf hlenυ hfields =>
      subst ha
      subst hb'
      subst hτf
      obtain ⟨⟨_, hlenα, hlenτ⟩, _⟩ := Value.WellFormed.adt_iff.mp hwa
      cases hb with
      | cons hb2 _ _ _ _ hfg =>
          injection hb2 with hT _ _ _ hυ
          subst hT
          subst hυ
          exact .struct rfl hlenα hlenτ hone rfl (fun k hk =>
            ih (TypeDecl.fieldTypes_wellFormed hD hwa k hk) (hfields k hk)
              (by
                have hsum := le_sumUpTo (fun k hk => (hfields k hk).size) k hk
                simp only [SubtypeT.size] at hn
                omega)
              (hfg k (by omega)))
      | _ => simp_all
/-! ## Closing the recursion

`ofSubtypeTStep` takes its own recursive call as a parameter — the discipline
`ComposeRec` and `ForgetRec` already use (`BC.Proofs.Transitivity.ForgetBack`) —
so the fixpoint is an ordinary **structural** recursion on a `Nat` fuel, and no
`termination_by`/`decreasing_by` is needed at all.  The fuel is the derivation's
own size plus one, so nothing is lost. -/

/-- **The fuel form.**  Structural on `n`; the step lemma discharges every
    recursive call against `h.size`, which strictly drops at each of the sixteen
    descents. -/
theorem Forgettable.ofSubtypeTFuel {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ (n : Nat) {Γ : LftCtx} {inside : Bool} {a b : Value}, a.WellFormed D Δ →
      (h : SubtypeT D Δ Γ a b) → h.size < n →
      Forgettable D Δ Γ inside b → Forgettable D Δ Γ inside a := by
  intro n
  induction n with
  | zero =>
      intro _ _ _ _ _ _ hn _
      exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
      intro _ _ _ _ hwa h hn hb
      exact Forgettable.ofSubtypeTStep hD n ih hwa h hn hb

/-- **Forgettability is preserved backwards along subtyping**, on a `Type`-valued
    derivation.  The fuel is the derivation's own size, so nothing is lost. -/
theorem Forgettable.ofSubtypeT {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : SubtypeT D Δ Γ a b)
    (hb : Forgettable D Δ Γ inside b) :
    Forgettable D Δ Γ inside a :=
  Forgettable.ofSubtypeTFuel hD (h.size + 1) hwa h (Nat.lt_succ_self _) hb

/-- **Forgettability is preserved backwards along subtyping.**

`Subtype-Bot`, `Subtype-MutableBorrow-Dead-Right`,
`Subtype-SharedBorrow-Dead-Right` and `Subtype-MutableLoan-Right` each carry a
`Forgettable` premise on their *source*, which is what makes `Subtype.trans`
depend on this statement.  Conversely `Forgettable-MutableBorrow` and
`-MutableBorrow-Endable` carry a subtyping premise between the borrow's current
and promise types, which has to be composed with the two sides of
`Subtype-MutableBorrow` — so this statement depends on transitivity, which is
why it is proved after `Subtype.trans` and uses it.

The proof is `Forgettable.ofSubtypeT` on the `Type`-valued mirror of the
derivation, which is where the recursion's descent is visible; `Subtype.nonemptyT`
supplies the mirror. -/
theorem Forgettable.of_subtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : Subtype D Δ Γ a b)
    (hb : Forgettable D Δ Γ inside b) :
    Forgettable D Δ Γ inside a :=
  Forgettable.ofSubtypeT hD hwa h.nonemptyT.some hb

/-- **Forgettability is preserved backwards along subtyping.**

Directional alias of `Forgettable.of_subtype`. -/
theorem Subtype.forgettable_left {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : Subtype D Δ Γ a b)
    (hb : Forgettable D Δ Γ inside b) :
    Forgettable D Δ Γ inside a :=
  Forgettable.of_subtype hD hwa h hb

/-
  suffices key : ∀ m : Nat,
      (∀ {Γ : LftCtx} {a b c : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b c →
        sizeOf b < m → Subtype D Δ Γ a c) ∧
      (∀ {Γ : LftCtx} {a b : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b (.bot b) →
        sizeOf b < m → Subtype D Δ Γ a (.bot a)) by
    exact (key (sizeOf v₁ + 1)).1 h₀ h₁ (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero =>
      exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
             fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ihm =>
    suffices key2 : ∀ k : Nat,
        (∀ {Γ : LftCtx} {a b c : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b c →
          sizeOf b < m + 1 → sizeOf a + sizeOf c < k → Subtype D Δ Γ a c) ∧
        (∀ {Γ : LftCtx} {a b : Value}, Subtype D Δ Γ a b → Subtype D Δ Γ b (.bot b) →
          sizeOf b < m + 1 → sizeOf a + sizeOf (Value.bot b) < k → Subtype D Δ Γ a (.bot a)) by
      exact ⟨fun {Γ a b c} h0 h1 hb => (key2 (sizeOf a + sizeOf c + 1)).1 h0 h1 hb (Nat.lt_succ_self _),
             fun {Γ a b} h0 h1 hb => (key2 (sizeOf a + sizeOf (Value.bot b) + 1)).2 h0 h1 hb (Nat.lt_succ_self _)⟩
    intro k
    induction k with
    | zero =>
        exact ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _),
               fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ihk =>
      have iht : ∀ {Γ' : LftCtx} {a b c : Value}, Subtype D Δ Γ' a b → Subtype D Δ Γ' b c →
          (sizeOf b < m ∨ (sizeOf b < m + 1 ∧ sizeOf a + sizeOf c < k)) → Subtype D Δ Γ' a c := by
        intro Γ' a b c h0 h1 hor
        rcases hor with h | ⟨hb, hs⟩
        · exact ihm.1 h0 h1 h
        · exact ihk.1 h0 h1 hb hs
      have ihf : ∀ {Γ' : LftCtx} {a b : Value}, Subtype D Δ Γ' a b → Subtype D Δ Γ' b (.bot b) →
          (sizeOf b < m ∨ (sizeOf b < m + 1 ∧ sizeOf a + sizeOf (Value.bot b) < k)) →
          Subtype D Δ Γ' a (.bot a) := by
        intro Γ' a b h0 h1 hor
        rcases hor with h | ⟨hb, hs⟩
        · exact ihm.2 h0 h1 h
        · exact ihk.2 h0 h1 hb hs
      refine ⟨?_, ?_⟩
      · -- transitivity
        intro Γ a b c h₀ h₁ hbm hsz
        cases h₀ with
        | refl heq => subst heq; exact h₁
        | botBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.botBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.botBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.botBot rfl rfl hcompat) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.botBot rfl rfl (Compat.trans hcompat hc1)
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | mutLoanDeadLeft he0 he1 hdead hs =>
            subst he0; subst he1
            exact Subtype.mutLoanDeadLeft rfl rfl hdead (iht hs h₁ (by simp at *; omega))
        | shrLoanDeadLeft he0 he1 hdead hs =>
            subst he0; subst he1
            exact Subtype.shrLoanDeadLeft rfl rfl hdead (iht hs h₁ (by simp at *; omega))
        | @mutBorrow _ _ _ a b _ _ _ _ he0 he1 hle hp hc =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutBorrow rfl rfl hle hp hc
            | mutBorrow he0' he1' hle1 hp1 hc1 =>
                injection he0' with eβ ep ec; subst_vars
                exact Subtype.mutBorrow rfl rfl (LftLe.trans hle1 hle)
                  (iht hp1 hp (by simp at *; omega)) (iht hc hc1 (by simp at *; omega))
            | mutBorrowBot he0' he1' hcompat1 hpc1 hbot1 =>
                injection he0' with eβ ep ec; subst_vars
                refine Subtype.mutBorrowBot rfl rfl
                  (Compat.trans (Subtype.mutBorrow rfl rfl hle hp hc).toCompat hcompat1)
                  (iht (iht (hc.mono (Ctx.Le.kill_self Γ _)) (hpc1.mono (Ctx.Le.kill_le hle))
                      (by simp at *; omega)) (hp.mono (Ctx.Le.kill_self Γ _))
                    (by simp at *; omega))
                  (ihf (hc.mono (Ctx.Le.kill_self Γ _)) (hbot1.mono (Ctx.Le.kill_le hle))
                    (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutBorrow rfl rfl hle hp hc).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutBorrow rfl rfl hle hp hc) hr (by simp at *; omega))
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrBorrow _ _ _ a b _ _ he0 he1 hle hss =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrBorrow rfl rfl hle hss
            | shrBorrow he0' he1' hle1 hss1 =>
                injection he0' with eβ ec; subst_vars
                exact Subtype.shrBorrow rfl rfl (LftLe.trans hle1 hle) (SharedSubtype.trans hss hss1)
            | shrBorrowBot he0' he1' hcompat1 =>
                injection he0' with eβ ec; subst_vars
                exact Subtype.shrBorrowBot rfl rfl
                  (Compat.trans (Subtype.shrBorrow rfl rfl hle hss).toCompat hcompat1)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrBorrow rfl rfl hle hss).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrBorrow rfl rfl hle hss) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @mutLoan _ _ _ a b _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutLoan rfl rfl hle hs
            | mutLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.mutLoan rfl rfl (LftLe.trans hle hle1)
                  (iht (hs.mono (Ctx.Le.kill_le hle1)) hs1 (by simp at *; omega))
            | mutLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.mutLoanDeadLeft rfl rfl (LftDead.leDead hd1 hle)
                  (iht (hs.mono (Ctx.Le.kill_dead hd1)) hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutLoan rfl rfl hle hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutLoan rfl rfl hle hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrLoan _ _ _ a b _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrLoan rfl rfl hle hs
            | shrLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.shrLoan rfl rfl (LftLe.trans hle hle1)
                  (iht hs hs1 (by simp at *; omega))
            | shrLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.shrLoanDeadLeft rfl rfl (LftDead.leDead hd1 hle)
                  (iht hs hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrLoan rfl rfl hle hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrLoan rfl rfl hle hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @box _ _ _ a b he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.box rfl rfl hs
            | box he0' he1' hs1 =>
                injection he0' with eσ; subst_vars
                exact Subtype.box rfl rfl (iht hs hs1 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.box rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.box rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' he1' hcompat1 hdrop1 =>
                injection he0' with eσ; subst_vars
                exact Subtype.boxBot rfl rfl
                  (Compat.trans (Subtype.box rfl rfl hs).toCompat hcompat1)
                  (ihf hs hdrop1 (by simp at *; omega))
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @pair _ _ _ a b _ _ he0 he1 hs1 hs2 =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.pair rfl rfl hs1 hs2
            | pair he0' he1' k1 k2 =>
                injection he0' with ea eb; subst_vars
                exact Subtype.pair rfl rfl (iht hs1 k1 (by simp at *; omega))
                  (iht hs2 k2 (by simp at *; omega))
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.pair rfl rfl hs1 hs2).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.pair rfl rfl hs1 hs2) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' he1' hcompat1 hdrop1 hdrop2 =>
                injection he0' with e₁ e₂; subst_vars
                exact Subtype.pairBot rfl rfl
                  (Compat.trans (Subtype.pair rfl rfl hs1 hs2).toCompat hcompat1)
                  (ihf hs1 hdrop1 (by simp at *; omega))
                  (ihf hs2 hdrop2 (by simp at *; omega))
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | boxBot he0 he1 hcompat hdrop =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.boxBot rfl rfl hcompat hdrop
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.boxBot rfl rfl hcompat hdrop).mono
                    (Ctx.Le.kill_self Γ _)) hr (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.boxBot rfl rfl hcompat hdrop) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with e; subst e; subst he1'
                exact Subtype.boxBot rfl rfl (Compat.trans hcompat hc1) hdrop
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | pairBot he0 he1 hcompat hdrop1 hdrop2 =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2).mono
                    (Ctx.Le.kill_self Γ _)) hr (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2) hr (by simp at *; omega))
            | botBot he0' he1' hc1 =>
                injection he0' with e; subst e; subst he1'
                exact Subtype.pairBot rfl rfl (Compat.trans hcompat hc1) hdrop1 hdrop2
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
        | litBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.litBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.litBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.litBot rfl rfl hcompat) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.litBot rfl rfl (Compat.trans hcompat hc1)
        | mutBorrowBot he0 he1 hcompat hpc hbot =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutBorrowBot rfl rfl hcompat hpc hbot
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutBorrowBot rfl rfl hcompat hpc hbot).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutBorrowBot rfl rfl hcompat hpc hbot) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.mutBorrowBot rfl rfl (Compat.trans hcompat hc1) hpc hbot
        | shrBorrowBot he0 he1 hcompat =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrBorrowBot rfl rfl hcompat
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrBorrowBot rfl rfl hcompat).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrBorrowBot rfl rfl hcompat) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' he1' hc1 =>
                injection he0' with hx; subst hx; subst he1'
                exact Subtype.shrBorrowBot rfl rfl (Compat.trans hcompat hc1)
        | @mutLoanRight _ _ _ a _ τ_r he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.mutLoanRight rfl rfl hs
            | mutLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.mutLoanRight rfl rfl
                  (iht (hs.mono (Ctx.Le.kill_le hle1)) hs1 (by simp at *; omega))
            | mutLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact iht (hs.mono (Ctx.Le.kill_dead hd1)) hs1 (by simp at *; omega)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.mutLoanRight rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.mutLoanRight rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | shrLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | shrLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
        | @shrLoanRight _ _ _ a _ τ_r he0 he1 hs =>
            subst he0; subst he1
            cases h₁ with
            | refl he => subst he; exact Subtype.shrLoanRight rfl rfl hs
            | shrLoan he0' he1' hle1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact Subtype.shrLoanRight rfl rfl (iht hs hs1 (by simp at *; omega))
            | shrLoanDeadLeft he0' he1' hd1 hs1 =>
                injection he0' with eα eσ; subst_vars
                exact iht hs hs1 (by simp at *; omega)
            | mutLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.mutLoanRight rfl rfl
                  (iht ((Subtype.shrLoanRight rfl rfl hs).mono (Ctx.Le.kill_self Γ _)) hr
                    (by simp at *; omega))
            | shrLoanRight he0' he1' hr =>
                subst he0'; subst he1'
                exact Subtype.shrLoanRight rfl rfl
                  (iht (Subtype.shrLoanRight rfl rfl hs) hr (by simp at *; omega))
            | mutBorrow he0' _ _ _ _ => nomatch he0'
            | shrBorrow he0' _ _ _ => nomatch he0'
            | mutLoan he0' _ _ _ => nomatch he0'
            | box he0' _ _ => nomatch he0'
            | pair he0' _ _ _ => nomatch he0'
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => nomatch he0'
            | mutBorrowBot he0' _ _ _ _ => nomatch he0'
            | shrBorrowBot he0' _ _ => nomatch he0'
            | mutLoanDeadLeft he0' _ _ _ => nomatch he0'
            | botBot he0' _ _ => nomatch he0'
      · -- forgettability monotonicity
        intro Γ a b hab hb hbm hsz
        cases hab with
        | refl heq => subst heq; exact hb
        | botBot he0 he1 hcompat => subst he0; exact Subtype.botBot rfl rfl (Compat_iff_shape.mpr (by simp [Value.shape]))
        | @mutLoanDeadLeft _ _ _ δ σ _ he0 he1 hd hs =>
            subst he0; subst he1
            have hself := ihf hs hb (by simp at *; omega)
            exact Subtype.mutLoanDeadLeft rfl rfl hd
              (Subtype.retarget hself (Compat.symm (Compat.mutLoan rfl Compat.refl)) (le_refl _))
        | @shrLoanDeadLeft _ _ _ δ σ _ he0 he1 hd hs =>
            subst he0; subst he1
            have hself := ihf hs hb (by simp at *; omega)
            exact Subtype.shrLoanDeadLeft rfl rfl hd
              (Subtype.retarget hself (Compat.symm (Compat.shrLoan rfl Compat.refl)) (le_refl _))
        | @mutBorrow _ _ _ α β _ _ _ _ he0 he1 hle hp hc =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow _ he1' _ _ _ => exact absurd he1' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' he1' hcompatB hpcB hbotB =>
                injection he0' with eβ ep ec; subst_vars
                exact Subtype.mutBorrowBot rfl rfl Compat.refl
                  (iht (iht (hc.mono (Ctx.Le.kill_self Γ _)) (hpcB.mono (Ctx.Le.kill_le hle))
                      (by simp at *; omega)) (hp.mono (Ctx.Le.kill_self Γ _))
                    (by simp at *; omega))
                  (ihf (hc.mono (Ctx.Le.kill_self Γ _)) (hbotB.mono (Ctx.Le.kill_le hle))
                    (by simp at *; omega))
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrBorrow _ _ _ α β _ _ he0 he1 hle hss =>
            subst he0; subst he1
            exact Subtype.shrBorrowBot rfl rfl Compat.refl
        | @mutLoan _ _ _ α β _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.mutLoan.sizeOf_spec])
                have h2 := ihf (hs.mono (Ctx.Le.kill_dead hdB)) h1 (by simp at *; omega)
                exact Subtype.mutLoanDeadLeft rfl rfl (LftDead.leDead hdB hle)
                  (Subtype.retarget h2 (Compat.symm (Compat.mutLoan rfl Compat.refl)) (le_refl _))
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrLoan _ _ _ α β _ _ he0 he1 hle hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.shrLoan.sizeOf_spec])
                have h2 := ihf hs h1 (by simp at *; omega)
                exact Subtype.shrLoanDeadLeft rfl rfl (LftDead.leDead hdB hle)
                  (Subtype.retarget h2 (Compat.symm (Compat.shrLoan rfl Compat.refl)) (le_refl _))
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | litBot he0 he1 hcompat =>
            subst he0; exact Subtype.litBot rfl rfl Compat.refl
        | mutBorrowBot he0 he1 hcompat hpc hbot =>
            subst he0; exact Subtype.mutBorrowBot rfl rfl Compat.refl hpc hbot
        | shrBorrowBot he0 he1 hcompat =>
            subst he0; exact Subtype.shrBorrowBot rfl rfl Compat.refl
        | boxBot he0 he1 _ hdrop =>
            subst he0; subst he1
            exact Subtype.boxBot rfl rfl Compat.refl hdrop
        | pairBot he0 he1 _ hdrop1 hdrop2 =>
            subst he0; subst he1
            exact Subtype.pairBot rfl rfl Compat.refl hdrop1 hdrop2
        | @box _ _ _ σ σ' he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box _ he1' _ => exact absurd he1' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' he1' _ hdrop =>
                injection he0' with eσ; subst_vars
                exact Subtype.boxBot rfl rfl Compat.refl
                  (ihf hs hdrop (by simp at *; omega))
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @pair _ _ _ σ₁ σ₂ σ₁' σ₂' he0 he1 hs1 hs2 =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair _ he1' _ _ => exact absurd he1' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' he1' _ hdrop1 hdrop2 =>
                injection he0' with e₁ e₂; subst_vars
                exact Subtype.pairBot rfl rfl Compat.refl
                  (ihf hs1 hdrop1 (by simp at *; omega))
                  (ihf hs2 hdrop2 (by simp at *; omega))
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @mutLoanRight _ _ _ α _ b_inner he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
            | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.mutLoan.sizeOf_spec])
                exact ihf (hs.mono (Ctx.Le.kill_dead hdB)) h1 (by simp at *; omega)
            | shrLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)
        | @shrLoanRight _ _ _ α _ b_inner he0 he1 hs =>
            subst he0; subst he1
            cases hb with
            | refl heq => exact absurd heq (by simp)
            | mutBorrow he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
            | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
            | box he0' _ _ => exact absurd he0' (by simp)
            | pair he0' _ _ _ => exact absurd he0' (by simp)
            | boxBot he0' _ _ _ => nomatch he0'
            | pairBot he0' _ _ _ _ => nomatch he0'
            | litBot he0' _ _ => exact absurd he0' (by simp)
            | mutBorrowBot he0' _ _ _ _ => exact absurd he0' (by simp)
            | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
            | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
            | shrLoanDeadLeft he0' he1' hdB hsB =>
                injection he0' with eβ eσ; subst_vars
                have h1 := Subtype.retarget hsB Compat.refl (by simp [Value.shrLoan.sizeOf_spec])
                exact ihf hs h1 (by simp at *; omega)
            | mutLoanRight _ he1' _ => exact absurd he1' (by simp)
            | shrLoanRight _ he1' _ => exact absurd he1' (by simp)
            | botBot he0' _ _ => exact absurd he0' (by simp)

-/

end BorrowCheck.BC

