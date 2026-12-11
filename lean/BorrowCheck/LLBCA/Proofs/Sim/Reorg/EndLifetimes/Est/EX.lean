module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.EvidenceBase
public import BorrowCheck.BC.Proofs.HR.CallPtrInst
public import BorrowCheck.BC.Proofs.MergeCompat

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # EX: endable sources of the declared field types of a folded header (P9)

`reports/bc3-inv-p9.md` §2, `reports/bc3-hcs-design-v17.md` R27.10, Round A. P9 (the open
obligation of `Value.EndableEvidence.adt_field_selfref`, Evidence.lean) narrowed to its
dead-anchor disjunct (P9′) reduces to **EX**: a folded header's endable source gives one to every declared field type,
at any existential lifetimes `η⃗`.

**EX is false in general** (`reports/bc3-w1-ex-headertyping.md`, Checkpoint 1, kernel-checked):
for `struct S<=T: Forget + Call>(exists 'x, &'x mut (⊥(T) | T))` the endable header `S<A>`, with `A`
a type variable without `Forget`, has the field type `&'e mut (⊥(A) | A)` at a dead `'e`, whose
only possible kill-step `A ≤ ⊥(A)` needs `A : Forget`. This file therefore proves:
* `EX`'s true cases: a BC-forgettable header (`EX_of_forgettable`) and an endable header with a
  pending lifetime argument (`EX_of_endable_pending`), at any existentials;
* EX at existentials that are not dead and valid (EX-live, `EXLive`), with instances at the
  constructor binders (`InstShape`): `EXLive_of_endable`, `EXLive_of_instG_adt` (case 5, whose
  `InstShape` form is open);
* P9′ from EX at the fold itself (`EXAt`), for all three evidence forms
  (`Value.EndableEvidence.adt_field_selfref_dead`). -/

/-- **EX**, the global form: FALSE in general (see the module docstring). Kept for reference
    only; no lemma uses it. The per-fold form actually assumed is `EXAt`. -/
def EX (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime) : Prop :=
  ∀ {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τs : List BC.Ty} {ηs : List Lifetime} {k : Nat},
    D.HasTypeDecl T T_d → BC.Ty.WellFormedL D Δ.toBC (.adt T αs τs) →
    BC.Tys.ClosedIn [] τs →
    BCValueEndableSource D Δ Γ Γv Alpha (.adt T αs τs) →
    (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) →
    BCValueEndableSource D Δ Γ Γv Alpha (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- EX's conclusion for a BC-forgettable header, at any existential arguments `γ?⃗`:
    `Forgettable.forgetHead`'s ADT clause quantifies over every `γ?⃗`
    (`TypeDecl.fieldTypes_forgettableLC_exists`). -/
theorem EX_of_forgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} {Α : BC.LftSet} {inside : Bool} {T : String} {T_d : BC.TypeDecl}
    {n k : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    {γs : List (Option Lifetime)} (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hw : BC.Ty.WellFormedL D Δ.toBC (.adt T αs τs)) (hτlc : BC.Tys.ClosedIn [] τs)
    (hf : BC.Forgettable D Δ.toBC (Γ.kill Alpha) Α inside (.adt T αs τs))
    (hk : k < (T_d.fieldTypesExists n αs τs γs).length) :
    BCValueEndableSource D Δ Γ Γv Alpha (T_d.fieldTypesExists n αs τs γs)[k] := by
  have hH := hf.forgetHead hD (hw.toWF ⟨coeList_LC αs, hτlc⟩)
  simp only [BC.ForgetHead, map_toFree?_coe] at hH
  exact BCValueEndableSource_of_forgettable (hH T_d hd n γs _ (List.getElem_mem hk))

/-- EX's conclusion for an endable header with a pending lifetime argument, at any existential
    arguments: Endable-Adt-Pending is the header's forgettability (`EX_of_forgettable`). -/
theorem EX_of_endable_pending {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} {T : String} {T_d : BC.TypeDecl} {n k : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {γs : List (Option Lifetime)}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hw : BC.Ty.WellFormedL D Δ.toBC (.adt T αs τs)) (hτlc : BC.Tys.ClosedIn [] τs)
    (hpend : BC.AdtLftPending (Γ.kill Alpha) αs)
    (he : BC.Ty.Endable D Δ.toBC (Γ.kill Alpha) (.adt T αs τs))
    (hk : k < (T_d.fieldTypesExists n αs τs γs).length) :
    BCValueEndableSource D Δ Γ Γv Alpha (T_d.fieldTypesExists n αs τs γs)[k] := by
  cases he with
  | adtPending hv _ _ hf =>
      rw [← hv] at hf
      exact EX_of_forgettable hD hd hw hτlc hf hk
  | @adt _ _ _ αs' _ hv _ hnp _ =>
      injection hv with _ hαs _
      have h := congrArg (List.map BC.LftVar.toFree?) hαs
      rw [map_toFree?_coe, List.map_map] at h
      simp only [Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at h
      exact absurd (h ▸ hpend) hnp
  | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv
  | resBorrow hv | resLoan hv | box hv | bot hv | fnPtr hv | cons hv | symbolic hv
  | ifThenElse hv | variants hv => cases hv

/-! ## Existential instances (P9″)

`reports/bc3-inv-p9-deadex.md` §3. The field types of a folded value instantiate, besides the
declared lifetimes, the existential lifetimes of its constructor: they are instances of a type
`f` forgettable in `T_d.ctorLftCtx n`, at the binders `T_d.ctorBinders n` and the arguments
`α⃗ ++ η⃗` (`InstShape`'s constructor case, LLBCα's existential `InstForgettable`). -/

/-- **`InstArgs` at the constructor binders**: the header's `InstArgs` (a non-pending endable
    header) extends to the existential lifetimes `η⃗` when they are not dead (`hη`) and valid
    (`hηv`). This is where P9″'s two premises enter. -/
theorem InstArgs.ctorBinders {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τs : List BC.Ty} {ηs : List Lifetime}
    (hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs) (hlenη : ηs.length = (T_d.ctorExists n).length)
    (hη : ∀ η ∈ ηs, ¬ BC.LftDead (Γ.kill Alpha) (some η))
    (hηv : ∀ η ∈ ηs, BC.LftLive Γv η) :
    InstArgs D Δ Γ Γv Alpha (T_d.ctorBinders n) (αs ++ ηs.map some) τs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hargs
  refine ⟨?_, h2, ?_, h4, ?_, h6, h7⟩
  · simp [BC.TypeDecl.ctorBinders, h1, hlenη]
  · intro i hi
    by_cases hia : i < αs.length
    · rw [List.getElem_append_left hia]; exact h3 i hia
    · have hj : i - αs.length < (ηs.map some).length := by
        simp only [List.length_append] at hi; omega
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_map]
      exact hη _ (List.getElem_mem _)
  · intro α hα
    rcases List.mem_append.mp hα with hα | hα
    · exact h5 α hα
    · obtain ⟨η, hη', rfl⟩ := List.mem_map.mp hα
      exact BC.LftValid_some.mpr (hηv η hη')

/-- `T_d.field_types n α⃗ τ⃗ η⃗` is `σ(f)` at `T_d.ctorBinders n` and `α⃗ ++ η⃗`. -/
theorem fieldTypes_eq_substDecl {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τs : List BC.Ty} {ηs : List Lifetime} (h1 : T_d.lifetimes.length = αs.length) :
    T_d.fieldTypesExists n αs τs (ηs.map some) = (T_d.ctor n).types.map (fun f =>
      f.substDecl (T_d.ctorBinders n) ((αs ++ ηs.map some).map BC.LftVar.ofOpt) τs) := by
  simp only [BC.TypeDecl.fieldTypesExists_eq_substDecl]
  congr 1
  funext f
  congr 2
  rw [BC.TypeDecl.mapIdx_getD_of_length h1.symm]

/-- The `k`-th field type of a header satisfying `InstArgs`, at existentials that are not dead
    and valid, is a `BCValueInstForgettable` instance, and its forgettable declared field is the
    witness: the data shared by the two halves of EX-live. -/
private theorem fieldType_instG {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl}
    (hd : D.HasTypeDecl T T_d) {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    {ηs : List Lifetime} (hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs)
    (hlenη : ηs.length = (T_d.ctorExists n).length)
    (hη : ∀ η ∈ ηs, ¬ BC.LftDead (Γ.kill Alpha) (some η))
    (hηv : ∀ η ∈ ηs, BC.LftLive Γv η) {k : Nat}
    (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    ∃ (hc : T_d.Consistent) (f : BC.Ty),
      BC.Forgettable D (T_d.ctorBinders n).tyVarCtx (T_d.ctorLftCtx n hc) ∅ false f ∧
      f.WellFormed D (T_d.ctorBinders n).tyVarCtx ∧ f.ValidLifetimes (T_d.ctorLftCtx n hc) ∧
      f.noEmptyLifetime ∧
      InstArgs D Δ Γ Γv Alpha (T_d.ctorBinders n) (αs ++ ηs.map some) τs ∧
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] =
        f.substDecl (T_d.ctorBinders n) ((αs ++ ηs.map some).map BC.LftVar.ofOpt) τs := by
  have hk' : k < (T_d.ctor n).types.length := by
    simpa only [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hk
  obtain ⟨f, hfk⟩ : ∃ f, (T_d.ctor n).types[k] = f := ⟨_, rfl⟩
  have hf : f ∈ (T_d.ctor n).types := hfk ▸ List.getElem_mem hk'
  have hnlt : n < T_d.constructors.length := by
    by_contra hn
    simp [BC.TypeDecl.ctor, List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
      BC.Constructor.types] at hf
  have hctor : T_d.ctor n ∈ T_d.constructors := BC.TypeDecl.ctor_mem hnlt
  have hwfd := hD.typeDecl hd
  have hc := hwfd.1
  have hval : f.ValidLifetimes (T_d.ctorLftCtx n hc) := by
    have hbound := (hc.1 _ hctor f hf).1
    exact BC.Ty.allLive_of_lifetimes f (fun a ha => hbound ha)
  refine ⟨hc, f, hwfd.2.2.2.2.2.1.types hnlt hf, hD.ctor_wellFormed hd n hf, hval,
    hc.2.2.1 _ hctor _ hf, hargs.ctorBinders hlenη hη hηv, ?_⟩
  simp only [fieldTypes_eq_substDecl hargs.1, List.getElem_map, hfk]

/-- **EX-live, dead-borrow half.** A field type of a header satisfying `InstArgs` (a non-pending
    endable header), at existentials that are not dead and valid, is dead-borrow sound. On the
    counterexample to EX (`reports/bc3-w1-ex-headertyping.md`, `&'e mut (⊥(A) | A)`), the
    mutable-borrow case is closed by `InstArgs.not_dead` at `'e`: exactly the step that fails
    when `'e` is dead. -/
theorem fieldType_deadBorrow_live {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl}
    (hd : D.HasTypeDecl T T_d) {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    {ηs : List Lifetime} (hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs)
    (hlenη : ηs.length = (T_d.ctorExists n).length)
    (hη : ∀ η ∈ ηs, ¬ BC.LftDead (Γ.kill Alpha) (some η))
    (hηv : ∀ η ∈ ηs, BC.LftLive Γv η) {k : Nat}
    (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    BCValueDeadBorrow D Δ (Γ.kill Alpha) (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
  obtain ⟨hc, f, hforget, hwf, hval, hne, hargs', heq⟩ :=
    fieldType_instG hD hd hargs hlenη hη hηv hk
  rw [heq]
  exact instForgettable_deadBorrow (T_b := T_d.ctorBinders n) hD hc.2.2.2.2.2.1
    (ctorLftCtx_live_sub hc) hargs' hforget hwf hval hne

/-- **EX-live, source half.** A field type of a header satisfying `InstArgs`, at existentials
    that are not dead and valid, is a `BCValueInstForgettable` instance at the constructor binders
    (its own endable source) and its children have endable sources. -/
theorem fieldType_childSources_live {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl}
    (hd : D.HasTypeDecl T T_d) {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    {ηs : List Lifetime} (hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs)
    (hlenη : ηs.length = (T_d.ctorExists n).length)
    (hη : ∀ η ∈ ηs, ¬ BC.LftDead (Γ.kill Alpha) (some η))
    (hηv : ∀ η ∈ ηs, BC.LftLive Γv η) {k : Nat}
    (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    BCValueInstForgettable D Δ Γ Γv Alpha (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
    BCValueChildSources D Δ Γ Γv Alpha (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
  obtain ⟨hc, f, hforget, hwf, hval, hne, hargs', heq⟩ :=
    fieldType_instG hD hd hargs hlenη hη hηv hk
  rw [heq]
  exact ⟨⟨T_d.ctorBinders n, T_d.ctorLftCtx n hc, ⟨T, T_d, hc, [], hd, List.nodup_nil, .inr ⟨n, (withLftsDecl_nil _).symm, rfl, nofun⟩⟩, _, τs,
      ∅, false, f, hargs', hforget, hwf, hval, hne, rfl⟩,
    instForgettable_childSources (T_b := T_d.ctorBinders n) hD
      ⟨T, T_d, hc, [], hd, List.nodup_nil, .inr ⟨n, (withLftsDecl_nil _).symm, rfl, nofun⟩⟩ hargs' hforget hwf hval hne⟩

/-- **EX-live** for a header that is endable itself (`reports/bc3-inv-p9-deadex.md` §3, cases
    1–2): at existentials that are not dead (`hη`) and valid (`hηv`), every declared field type
    has a generalized endable source. A pending header is forgettable (`EX_of_endable_pending`,
    any `η⃗`); a non-pending one gives `InstArgs` (as in `endable_live_childSources`), hence
    `fieldType_childSources_live`. -/
theorem EXLive_of_endable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} {T : String} {T_d : BC.TypeDecl} {n k : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {ηs : List Lifetime}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hw : BC.Ty.WellFormedL D Δ.toBC (.adt T αs τs)) (hτlc : BC.Tys.ClosedIn [] τs)
    (he : BC.Ty.Endable D Δ.toBC (Γ.kill Alpha) (.adt T αs τs))
    (hlive : (BC.Ty.adt T αs τs).ValidLifetimes Γv)
    (hlenη : ηs.length = (T_d.ctorExists n).length)
    (hη : ∀ η ∈ ηs, ¬ BC.LftDead (Γ.kill Alpha) (some η))
    (hηv : ∀ η ∈ ηs, BC.LftLive Γv η)
    (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    BCValueEndableSource D Δ Γ Γv Alpha (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
  by_cases hpend : BC.AdtLftPending (Γ.kill Alpha) αs
  · exact (EX_of_endable_pending hD hd hw hτlc hpend he hk)
  cases he with
  | adtPending hv _ hp _ =>
      injection hv with _ hαs _
      have h := congrArg (List.map BC.LftVar.toFree?) hαs
      rw [map_toFree?_coe, List.map_map] at h
      simp only [Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at h
      exact absurd (h ▸ hp) hpend
  | @adt _ _ T_d' αs' _ hv hd' hnp hsel =>
      injection hv with hT hαs hτs
      subst hT hτs
      have h := congrArg (List.map BC.LftVar.toFree?) hαs
      rw [map_toFree?_coe, List.map_map] at h
      simp only [Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at h
      subst h
      obtain rfl := hd.unique hd'
      obtain ⟨⟨T_d'', hd'', hlenα, hlenτ⟩, hargsL⟩ := BC.Ty.WellFormedL.adt_iff.mp hw
      obtain rfl := hd.unique hd''
      rw [BC.Ty.ValidLifetimes_adt] at hlive
      have hτc : ∀ v ∈ τs, v.Closed := fun v hv => BC.Tys.LC_iff.mp hτlc v hv
      have hargs : InstArgs D Δ Γ Γv Alpha T_d αs τs :=
        ⟨by simpa only [length_coe] using hlenα, hlenτ,
          fun i hi hdead => hnp ⟨i, by simpa using hi, by simpa using hdead⟩, hsel,
          fun α hα => BC.LftValidV_ofOpt.mp (hlive.1 _ (by
            rw [coeLft_eq_map]; exact List.mem_map_of_mem hα)),
          BC.Tys.ValidLifetimes.of_forall hlive.2,
          fun v hv => (hargsL v hv).toWF (hτc v hv)⟩
      exact BCValueEndableSource_of_inst
        (fieldType_childSources_live hD hd hargs hlenη hη hηv hk).1
  | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv
  | resBorrow hv | resLoan hv | box hv | bot hv | fnPtr hv | cons hv | symbolic hv
  | ifThenElse hv | variants hv => cases hv

/-- The forgettable form at a field of a fold with a dead anchor (no `Ω` needed): the anchor pairs
    `ζ ≤ η` hold by Lft-Dead-Le. -/
theorem Value.EndableEvidence.adt_field_forgettable_dead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γv Γf : BC.LftCtx} {Alpha : Finset Lifetime} {Αf : BC.LftSet} {inside : Bool}
    {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {i : Nat}
    (hle : BC.Ctx.Le Γf (Γ.kill Alpha))
    (hf : Forgettable D Δ Γf Αf inside (.adt T n cons αs τs vs ηs ζ φ))
    (hζ : BC.LftDead (Γ.kill Alpha) ζ) (hi : i < vs.length) :
    vs[i].EndableEvidence D Δ Γ Γv Alpha :=
  Value.EndableEvidence.adt_field_forgettable hle hf (fun _ _ hz _ => .deadLe (hz ▸ hζ)) hi

/-- **EX at one fold** (per-fold form of `EX`): the header's endable source gives one to the
    `i`-th declared field type at the fold's own existentials `η⃗`. FALSE in general only where
    `EX` is, at a non-pending endable header with a dead existential; how callers discharge it:
    * a BC-forgettable header: `EX_of_forgettable` (any `η⃗`);
    * an endable header with a pending lifetime argument: `EX_of_endable_pending` (any `η⃗`);
    * a non-pending endable header (`InstArgs`), at existentials not dead (`hη`) and valid
      (`hηv`): `fieldType_childSources_live`;
    * a header below an endable or instantiated-forgettable ADT: `EXLive_of_subtypeTF`
      (case 5 through `EXLive_of_instG_adt`). -/
def EXAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime)
    (T : String) (n : Nat) (αs : List (Option Lifetime)) (τs : List BC.Ty)
    (ηs : List Lifetime) (i : Nat) : Prop :=
  ∀ {T_d : BC.TypeDecl}, D.HasTypeDecl T T_d →
    BCValueEndableSource D Δ Γ Γv Alpha (.adt T αs τs) →
    (hk : i < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) →
    BCValueEndableSource D Δ Γ Γv Alpha (T_d.fieldTypesExists n αs τs (ηs.map some))[i]

/-- **P9′** (`reports/bc3-inv-p9.md` §2.1): `Value.EndableEvidence.adt_field_selfref` with its
    first disjunct only, the anchor dead in `K = kill(Γ, Α)`, from EX at this fold (`EXAt`).
    * `.forgettable`: `Value.EndableEvidence.adt_field_forgettable_dead`.
    * `.endable` / `.source`: through `forgettable_or_source`, the field is typed in
      `kill(Γ_w, ζ) ≤ K`, at the declared field type, whose endable source is `hEX`'s. -/
theorem Value.EndableEvidence.adt_field_selfref_dead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γv Γw : BC.LftCtx} {Alpha : Finset Lifetime}
    {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {i : Nat} {Α : BC.LftSet}
    (hEX : ∀ lfts θ₀, αs = some (lfts, θ₀) → EXAt D Δ Γ Γv Alpha T n lfts τs ηs i)
    (hD : D.WellFormed) (hle : BC.Ctx.Le Γw (Γ.kill Alpha))
    (hwf : (Value.adt T n cons αs τs vs ηs ζ φ).WellFormed D Δ Γw Α true)
    (hvalid : (Value.adt T n cons αs τs vs ηs ζ φ).AllValidLifetimes Γv)
    (he : (Value.adt T n cons αs τs vs ηs ζ φ).EndableEvidence D Δ Γ Γv Alpha)
    (hfold : ¬ (ηs = [] ∧ ζ = none))
    (hζ : BC.LftDead (Γ.kill Alpha) ζ)
    (hi : i < vs.length) :
    vs[i].EndableEvidence D Δ Γ Γv Alpha := by
  cases cons with
  | true =>
      exfalso
      obtain ⟨T_d, -, -, -, -, -, hc, -⟩ := hwf
      obtain ⟨h1, h2, -⟩ := hc rfl
      exact hfold ⟨h1, h2⟩
  | false =>
      cases αs with
      | none =>
          exfalso
          obtain ⟨T_d, -, hshape, -⟩ := id hwf
          simp at hshape
      | some lfts =>
          obtain ⟨lfts, θ₀⟩ := lfts
          rcases he.forgettable_or_source hD hwf hvalid with ⟨Αf, inside, Γf, hle', hf⟩ | hsrc
          · exact Value.EndableEvidence.adt_field_forgettable_dead hle' hf hζ hi
          simp only [Value.toBC] at hsrc
          obtain ⟨T_d, hd, -, -, -, -, -, -, hlenf, -, hhas, -, -⟩ := hwf
          simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
            at hlenf hhas
          have hiField : i < (T_d.fieldTypesExists n lfts τs (ηs.map some)).length := by
            rw [← hlenf]; exact hi
          have htype := hhas trivial i hi hiField
          exact .source rfl (BCValueEndableSource_mono
            (htype.mono ((hle.kill ζ).trans (BC.Ctx.Le.kill_dead hζ)))
            (hEX lfts θ₀ rfl hd hsrc hiField))

/-! ## EX at live existentials for every header source (cases 4–5)

`reports/bc3-inv-p9-deadex.md` §3. A header source is a supertype of the header that is endable,
BC-forgettable or an instantiated-forgettable type (`BCValueEndableSource`). Trans-free subtyping
from an ADT reaches an ADT of the same declaration (Subtype-Adt; the field types then compare by
`BC.TypeDecl.fieldTypes_subtype`, at any existentials), or wraps it in loans, or forgets it. The
instantiated-forgettable ADT `σ(g)` (case 5) gives its fields through `g`'s forgettability: in a
context extended by fresh live lifetimes `g⃗` (`BC.LftCtx.freshBelow`), the field types of `g` at
`g⃗` are forgettable, and instantiating them through the binders extended by `g⃗`, at the arguments
extended by `η⃗`, gives `σ`'s field types at `η⃗` (the capture-avoiding variant of
`BC.TypeDecl.fieldTypes_substDecl_getElem`). -/

theorem withLftsDecl_lftArg_old {L : Type} {T_b : BC.TypeDecl} {gs : List Lifetime}
    {αs ηs : List (Option L)} (hlen : T_b.lifetimes.length = αs.length) {x : Lifetime}
    (hx : x ∉ gs) : (withLftsDecl T_b gs).lftArg (αs ++ ηs) x = T_b.lftArg αs x := by
  simp only [BC.TypeDecl.lftArg]
  rw [withLftsDecl_lifetimes, List.findIdx?_append]
  cases hidx : T_b.lifetimes.findIdx? (fun b => b.name = x) with
  | some i =>
      have hi : i < T_b.lifetimes.length := (List.findIdx?_eq_some_iff_getElem.mp hidx).1
      simp only [Option.some_or]
      rw [List.getElem?_append_left (by omega)]
  | none =>
      have hnone : (gs.map (fun γ => (⟨γ, .invariant⟩ : BC.LftBinder))).findIdx?
          (fun b => b.name = x) = none := by
        rw [List.findIdx?_eq_none_iff]
        intro b hb
        obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hb
        simp only [decide_eq_false_iff_not]
        rintro rfl
        exact hx hγ
      simp [hnone]

theorem withLftsDecl_lftArg_new {L : Type} {T_b : BC.TypeDecl} {gs : List Lifetime}
    {αs ηs : List (Option L)} (hlen : T_b.lifetimes.length = αs.length)
    (hfresh : ∀ g ∈ gs, g ∉ T_b.boundLifetimes) (hnd : gs.Nodup) {l : Nat}
    (hl : l < gs.length) (hlη : l < ηs.length) :
    (withLftsDecl T_b gs).lftArg (αs ++ ηs) gs[l] = ηs[l] := by
  simp only [BC.TypeDecl.lftArg]
  rw [withLftsDecl_lifetimes, List.findIdx?_append]
  have hnone : T_b.lifetimes.findIdx? (fun b => b.name = gs[l]) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro b hb
    simp only [decide_eq_false_iff_not]
    intro hname
    apply hfresh _ (List.getElem_mem hl)
    simp only [BC.TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
    exact ⟨b, hb, hname⟩
  have hidx : (gs.map (fun γ => (⟨γ, .invariant⟩ : BC.LftBinder))).findIdx?
      (fun b => b.name = gs[l]) = some l := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨by simpa using hl, by simp, fun j hj => ?_⟩
    simp only [List.getElem_map, decide_eq_true_eq]
    intro h
    have := (List.Nodup.getElem_inj_iff hnd).mp h
    omega
  simp only [hnone, hidx, Option.none_or, Option.map_some]
  rw [List.getElem?_append_right (by omega)]
  simp [← hlen, List.getElem?_eq_getElem hlη]

private theorem LftVarConstraint.mem_lifetimes {C : List BC.LftVarConstraint} {c : BC.LftVarConstraint}
    (hc : c ∈ C) {x : Lifetime}
    (hx : x ∈ BC.LftVar.freeLifetimes c.shorter ∨ x ∈ BC.LftVar.freeLifetimes c.longer) :
    x ∈ BC.LftVarConstraint.lifetimes C := by
  unfold BC.LftVarConstraint.lifetimes
  suffices H : ∀ (acc : Finset Lifetime) (C : List BC.LftVarConstraint), c ∈ C →
      x ∈ C.foldl (fun acc c =>
        acc ∪ BC.LftVar.freeLifetimes c.shorter ∪ BC.LftVar.freeLifetimes c.longer) acc from
    H ∅ C hc
  have hmono : ∀ (acc : Finset Lifetime) (C : List BC.LftVarConstraint), x ∈ acc →
      x ∈ C.foldl (fun acc c =>
        acc ∪ BC.LftVar.freeLifetimes c.shorter ∪ BC.LftVar.freeLifetimes c.longer) acc := by
    intro acc C hacc
    induction C generalizing acc with
    | nil => exact hacc
    | cons d C ih =>
        simp only [List.foldl_cons]
        exact ih _ (Finset.mem_union_left _ (Finset.mem_union_left _ hacc))
  intro acc C hc
  induction C generalizing acc with
  | nil => cases hc
  | cons d C ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hc with rfl | hc
      · apply hmono
        rcases hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
        · exact Finset.mem_union_right _ hx
      · exact ih _ hc

/-- `σ(ℓ^?)` only reads the lifetime arguments at its free lifetime. -/
theorem BC.TypeDecl.substLftVar_congr_on {T_d T_d' : BC.TypeDecl}
    {αs αs' : List (Option BC.LftVar)} (a : Option BC.LftVar)
    (h : ∀ x ∈ BC.LftVar.freeLifetimes a, T_d.lftArg αs x = T_d'.lftArg αs' x) :
    T_d.substLftVar αs a = T_d'.substLftVar αs' a := by
  rcases a with _ | ⟨x⟩ | ⟨d, i⟩
  · rfl
  · exact h x (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
  · rfl

/-- **An instantiation only reads its lifetime arguments at the lifetimes of the type**
    (`BC.Ty.substDecl_congr_lftArg`, restricted to the occurring lifetimes, for two
    declarations with the same type variables). -/
theorem BC.Ty.substDecl_congr_lftArg_on {T_d T_d' : BC.TypeDecl}
    (htv : T_d.typeVars = T_d'.typeVars) :
    ∀ (τ : BC.Ty) {αs αs' : List (Option BC.LftVar)} (τs : List BC.Ty),
      (∀ x ∈ τ.fullLifetimes, T_d.lftArg αs x = T_d'.lftArg αs' x) →
      τ.substDecl T_d αs τs = τ.substDecl T_d' αs' τs := by
  have hl : ∀ {x : Lifetime} {vs : List BC.Ty} {v : BC.Ty}, v ∈ vs → x ∈ v.fullLifetimes →
      x ∈ vs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ := fun hv hx =>
    BC.Tys.mem_foldl_fullLifetimes_iff.mpr (.inr ⟨_, hv, hx⟩)
  refine BC.Ty.induct ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intro _ _ _ _ _; simp only [BC.Ty.substDecl]
  case symbolic => intro _ _ _ _ _ _; simp only [BC.Ty.substDecl]
  case var => intro _ _ _ _ _; simp only [BC.Ty.substDecl, BC.TypeDecl.tyArg, htv]
  case tuple =>
    intro vs ih αs αs' τs h
    simp only [BC.Ty.substDecl]
    exact congrArg BC.Ty.tuple (List.map_congr_left fun v hv =>
      ih v hv τs fun x hx => h x (by simp only [BC.Ty.fullLifetimes]; exact hl hv hx))
  case mutBorrow =>
    intro α p c ihp ihc αs αs' τs h
    simp only [BC.Ty.substDecl,
      BC.TypeDecl.substLftVar_congr_on α fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx]),
      ihp τs fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx]),
      ihc τs fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx])]
  case shrBorrow =>
    intro α τ ih αs αs' τs h
    simp only [BC.Ty.substDecl,
      BC.TypeDecl.substLftVar_congr_on α fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx]),
      ih τs fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx])]
  case mutLoan =>
    intro α τ ih αs αs' τs h
    simp only [BC.Ty.substDecl,
      BC.TypeDecl.substLftVar_congr_on α fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx]),
      ih τs fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx])]
  case shrLoan =>
    intro α τ ih αs αs' τs h
    simp only [BC.Ty.substDecl,
      BC.TypeDecl.substLftVar_congr_on α fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx]),
      ih τs fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx])]
  case resLoan =>
    intro α p c β f ihp ihc ihf αs αs' τs h
    simp only [BC.Ty.substDecl,
      BC.TypeDecl.substLftVar_congr_on α fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx]),
      BC.TypeDecl.substLftVar_congr_on β fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx]),
      ihp τs fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx]),
      ihc τs fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx]),
      ihf τs fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx])]
  case resBorrow =>
    intro α p β f ihp ihf αs αs' τs h
    simp only [BC.Ty.substDecl,
      BC.TypeDecl.substLftVar_congr_on α fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx]),
      BC.TypeDecl.substLftVar_congr_on β fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx]),
      ihp τs fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx]),
      ihf τs fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx])]
  case box =>
    intro τ ih αs αs' τs h
    simp only [BC.Ty.substDecl, ih τs fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx])]
  case bot =>
    intro τ ih αs αs' τs h
    simp only [BC.Ty.substDecl, ih τs fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx])]
  case adt =>
    intro U βs vs ih αs αs' τs h
    simp only [BC.Ty.substDecl]
    rw [List.map_congr_left fun b hb => BC.TypeDecl.substLftVar_congr_on b fun x hx => h x (by
        simp only [BC.Ty.fullLifetimes]
        refine Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨b, hb, ?_⟩))
        simpa [BC.LftVar.freeLifetimes] using hx),
      List.map_congr_left fun v hv => ih v hv τs fun x hx => h x (by
        simp only [BC.Ty.fullLifetimes]; exact Finset.mem_union_right _ (hl hv hx))]
  case cons =>
    intro U n vs us ihv ihu αs αs' τs h
    simp only [BC.Ty.substDecl]
    rw [List.map_congr_left fun v hv => ihv v hv τs fun x hx => h x (by
        simp only [BC.Ty.fullLifetimes]; exact Finset.mem_union_left _ (hl hv hx)),
      List.map_congr_left fun v hv => ihu v hv τs fun x hx => h x (by
        simp only [BC.Ty.fullLifetimes]
        exact Finset.mem_union_right _ (BC.Tys.mem_foldl_fullLifetimes_iff.mpr
          (.inr ⟨_, hv, hx⟩)))]
  case fnPtr =>
    intro n C vs τ ihs ih αs αs' τs h
    have h' : ∀ x ∈ (BC.Ty.fnPtr n C vs τ).fullLifetimes,
        T_d.lftArg (αs.map (·.map (BC.LftVar.shift 0))) x =
        T_d'.lftArg (αs'.map (·.map (BC.LftVar.shift 0))) x := fun x hx => by
      rw [← BC.TypeDecl.lftArg_map rfl, ← BC.TypeDecl.lftArg_map rfl, h x hx]
    simp only [BC.Ty.substDecl, BC.TypeDecl.substConstraints]
    rw [List.map_congr_left fun c hc => by
        rw [BC.TypeDecl.substLftVar_congr_on c.shorter fun x hx => h' x (by
              simp only [BC.Ty.fullLifetimes]
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (LftVarConstraint.mem_lifetimes hc (.inl hx)))),
          BC.TypeDecl.substLftVar_congr_on c.longer fun x hx => h' x (by
              simp only [BC.Ty.fullLifetimes]
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (LftVarConstraint.mem_lifetimes hc (.inr hx))))],
      List.map_congr_left fun v hv => ihs v hv _ fun x hx => h' x (by
        simp only [BC.Ty.fullLifetimes]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (hl hv hx))),
      ih _ fun x hx => h' x (by
        simp only [BC.Ty.fullLifetimes]; exact Finset.mem_union_right _ hx)]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ αs αs' τs h
    simp only [BC.Ty.substDecl,
      ih₀ τs fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx]),
      ih₁ τs fun x hx => h x (by simp [BC.Ty.fullLifetimes, hx])]
  case variants =>
    intro U vs V ihv ihV αs αs' τs h
    rw [BC.Ty.substDecl_variants, BC.Ty.substDecl_variants]
    congr 1
    · exact List.map_congr_left fun v hv => ihv v hv τs fun x hx =>
        h x (BC.Ty.mem_fullLifetimes_variants.mpr (.inl (hl hv hx)))
    · refine List.map_congr_left fun o ho => ?_
      cases o with
      | none => rfl
      | some ws =>
          simp only [Option.map_some, Option.some.injEq]
          exact List.map_congr_left fun w hw => ihV ws ho w hw τs fun x hx =>
            h x (BC.Ty.mem_fullLifetimes_variants.mpr (.inr ⟨ws, ho, w, hw, hx⟩))

/-- BC forgettability survives placing a fresh lifetime below the live ones, at any index not
    mentioning it (`BC.Forgettable.freshBelow_of_not_mem` at `∅`). -/
theorem forgettable_freshBelow_gen {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {γ : Lifetime} (hγ : γ ∉ Γ.live) {Α : BC.LftSet} {inside : Bool} {a : BC.Ty}
    (h : BC.Forgettable D Δ Γ Α inside a) (ha : γ ∉ a.fullLifetimes) (hΑ : some γ ∉ Α) :
    BC.Forgettable D Δ (Γ.freshBelow γ) Α inside a := by
  obtain ⟨γ', hγ'⟩ := BC.Lifetime.exists_fresh (insert γ (Γ.freshBelow γ).live)
  simp only [Finset.mem_insert, not_or] at hγ'
  have hcol := h.collapse (BC.LftMorph.freshBelow_away hγ hγ'.2)
  have himg : Α.image (Option.map (fun x => if x = γ then γ' else x)) = Α := by
    conv_rhs => rw [← Finset.image_id (s := Α)]
    refine Finset.image_congr fun o ho => ?_
    rcases o with _ | x
    · rfl
    · have hx : x ≠ γ := fun hx => hΑ (hx ▸ ho)
      simp [hx]
  rwa [himg, BC.Ty.substLifetimes_eq_self fun x hx => by
    simp [show x ≠ γ from fun h => ha (h ▸ hx)]] at hcol

theorem forgettable_freshBelows {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Α : BC.LftSet}
    {inside : Bool} {a : BC.Ty} :
    ∀ {gs : List Lifetime} {Γ : BC.LftCtx}, (∀ g ∈ gs, g ∉ Γ.live) → gs.Nodup →
      (∀ g ∈ gs, g ∉ a.fullLifetimes) → (∀ g ∈ gs, some g ∉ Α) →
      BC.Forgettable D Δ Γ Α inside a →
      BC.Forgettable D Δ (gs.foldl BC.LftCtx.freshBelow Γ) Α inside a
  | [], _, _, _, _, _, h => h
  | g :: gs, Γ, hΓ, hnd, ha, hΑ, h => by
      simp only [List.foldl_cons]
      have hnd' := List.nodup_cons.mp hnd
      refine forgettable_freshBelows (fun g' hg' hl => ?_) hnd'.2
        (fun g' hg' => ha g' (List.mem_cons_of_mem _ hg'))
        (fun g' hg' => hΑ g' (List.mem_cons_of_mem _ hg'))
        (forgettable_freshBelow_gen (hΓ g (List.mem_cons_self ..)) h (ha g (List.mem_cons_self ..))
          (hΑ g (List.mem_cons_self ..)))
      change g' ∈ insert g Γ.live at hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hnd'.1 hg'
      · exact hΓ g' (List.mem_cons_of_mem _ hg') hl

/-- `InstArgs` at binders extended by `g⃗`, at arguments extended by existentials that are not
    dead and valid (`InstArgs.ctorBinders` for any extension). -/
theorem InstArgs.withLfts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} {T_b : BC.TypeDecl} {gs : List Lifetime}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {ηs : List Lifetime}
    (hargs : InstArgs D Δ Γ Γv Alpha T_b αs τs) (hlenη : ηs.length = gs.length)
    (hη : ∀ η ∈ ηs, ¬ BC.LftDead (Γ.kill Alpha) (some η))
    (hηv : ∀ η ∈ ηs, BC.LftLive Γv η) :
    InstArgs D Δ Γ Γv Alpha (withLftsDecl T_b gs) (αs ++ ηs.map some) τs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hargs
  refine ⟨?_, h2, ?_, h4, ?_, h6, h7⟩
  · simp [withLftsDecl_lifetimes, h1, hlenη]
  · intro i hi
    by_cases hia : i < αs.length
    · rw [List.getElem_append_left hia]; exact h3 i hia
    · rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_map]
      exact hη _ (List.getElem_mem _)
  · intro α hα
    rcases List.mem_append.mp hα with hα | hα
    · exact h5 α hα
    · obtain ⟨η, hη', rfl⟩ := List.mem_map.mp hα
      exact BC.LftValid_some.mpr (hηv η hη')

/-- `BC.TypeDecl.fieldTypes_noEmptyLifetime_eraseLayout` at nonempty existential arguments: an
    instantiated field has no empty lifetime outside its layout annotations. -/
theorem fieldTypesExists_noEmptyLifetime_eraseLayout {D : BC.DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : BC.TypeDecl} (hd : D.HasTypeDecl U U_d)
    {βs : List (Option Lifetime)} {υs : List BC.Ty}
    (hlen : U_d.lifetimes.length = βs.length)
    (hβ : ∀ β ∈ βs, β ≠ none) (hυ : ∀ υ ∈ υs, υ.noEmptyLifetime)
    {n : Nat} {γs : List (Option Lifetime)} (hlenγ : γs.length = (U_d.ctorExists n).length)
    (hγ : ∀ γ ∈ γs, γ ≠ none) {f : BC.Ty} (hf : f ∈ U_d.fieldTypesExists n βs υs γs) :
    f.eraseLayout.noEmptyLifetime := by
  rw [BC.TypeDecl.fieldTypesExists_eq_substDecl, BC.TypeDecl.mapIdx_getD_of_length hlen.symm]
    at hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  have hctor : U_d.ctor n ∈ U_d.constructors := by
    simp only [BC.TypeDecl.ctor] at hg ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hg; simp at hg
    | some Ctor => simpa using List.mem_of_getElem? hn
  rw [← BC.Ty.eraseLayout_substDecl_eraseLayout]
  refine BC.Ty.noEmptyLifetime_eraseLayout _ (BC.Ty.noEmptyLifetime_substDecl
    (by simp [BC.TypeDecl.ctorBinders, hlen, hlenγ]) (fun b hb => ?_) hυ
    (BC.Ty.noEmptyLifetime_eraseLayout _ ((hD.typeDecl hd).1.2.2.1 _ hctor g hg))
    (fun x hx => by
      have hx' := ((hD.typeDecl hd).1.1 _ hctor g hg).1 (BC.Ty.fullLifetimes_eraseLayout g x hx)
      simpa [BC.TypeDecl.boundLifetimes, BC.TypeDecl.ctorBinders, BC.TypeDecl.ctorExists,
        or_comm] using hx'))
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  rcases List.mem_append.mp ha with ha | ha
  · simpa using hβ a ha
  · simpa using hγ a ha

/-- **Case 5's core: the field types of an instantiated-forgettable ADT, at existentials that
    are not dead and valid, have generalized endable sources.** For `σ(g)` with `g = U<β⃗, A⃗>`
    forgettable in `Γd`: pick fresh `g⃗`; `g` stays forgettable in `Γd` extended by `g⃗` live
    (`BC.Forgettable.freshBelows`), so its field types at `g⃗` are forgettable there
    (`ForgetHead`); instantiating them through `T_b` extended by `g⃗` at `α⃗ ++ η⃗` gives `σ(g)`'s
    field types at `η⃗` (`BC.TypeDecl.fieldTypes_substDecl`, `withLftsDecl_lftArg_*`,
    `BC.Ty.substDecl_congr_lftArg_on`). If `g` is a type variable, `σ(g)` is an endable
    argument (`EXLive_of_endable`). The instance obtained for `g = U<β⃗, A⃗>` is at the binders
    `T_b` extended by `g⃗`, in `Γd` extended by `g⃗` (`InstShape.extend`). -/
theorem EXLive_of_instG_adt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl}
    {n k : Nat} {αs' : List (Option Lifetime)} {τs' : List BC.Ty} {ηs : List Lifetime}
    (hinst : BCValueInstForgettable D Δ Γ Γv Alpha (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hd : D.HasTypeDecl T T_d) (hlenη : ηs.length = (T_d.ctorExists n).length)
    (hη : ∀ η ∈ ηs, ¬ BC.LftDead (Γ.kill Alpha) (some η))
    (hηv : ∀ η ∈ ηs, BC.LftLive Γv η)
    (hk : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length) :
    BCValueEndableSource D Δ Γ Γv Alpha (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k] := by
  obtain ⟨T_b, Γd, hsh, αs, τs, Α_d, inside, f, hargs, hf, hw, hv, hn, he⟩ := hinst
  cases f with
  | var a =>
      have hH := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hH
      obtain ⟨hend, hlive, hw'⟩ := hargs.tyVar hsh.nodup hH
      simp only [BC.Ty.substDecl] at he
      rw [← he] at hend hlive hw'
      have hτlc : BC.Tys.ClosedIn [] τs' := (BC.Ty.WellFormed.closed _ hw').2
      rw [← coeLft_eq_map] at hend hlive hw'
      exact EXLive_of_endable hD hd hw'.toL hτlc hend hlive hlenη hη hηv hk
  | adt U βs As =>
      simp only [BC.Ty.substDecl] at he
      injection he with hU hβ hA
      subst hU hA
      obtain ⟨⟨U_d, hdU, hlenβ, hlenA⟩, hAwf, hβcl⟩ := BC.Ty.WellFormed.adt_iff.mp hw
      obtain rfl := hd.unique hdU
      have hval := hv
      rw [BC.Ty.ValidLifetimes_adt] at hval
      have hne := hn
      simp only [BC.Ty.noEmptyLifetime] at hne
      obtain ⟨βs', rfl⟩ : ∃ βs' : List (Option Lifetime), βs = βs'.map BC.LftVar.ofOpt := by
        refine ⟨βs.map BC.LftVar.toFree?, ?_⟩
        rw [List.map_map]
        conv_lhs => rw [← List.map_id βs]
        refine List.map_congr_left fun β hβ => ?_
        exact (BC.LftVar.ofOpt_toFree?_of_closed (hβcl β hβ)).symm
      have hβl : ∀ β ∈ βs', BC.LftValid Γd β := fun β hβ =>
        BC.LftValidV_ofOpt.mp (hval.1 _ (List.mem_map_of_mem hβ))
      have hβn : ∀ β ∈ βs', β ≠ none := fun β hβ hβn =>
        hne.1 _ (List.mem_map_of_mem hβ) (by rw [hβn]; rfl)
      rw [BC.TypeDecl.map_substLftVar_ofOpt] at hβ
      have hαs' : αs' = βs'.map (fun b => b.bind (T_b.lftArg αs)) :=
        List.map_injective_iff.mpr (fun _ _ h => BC.LftVar.ofOpt_inj.mp h) hβ
      subst hαs'
      -- fresh existential binders
      classical
      obtain ⟨gs, hlenG, hndG, hfreshG⟩ := BC.Lifetime.exists_fresh_list
        (Γd.live ∪ T_b.boundLifetimes ∪ (BC.Ty.adt T (βs'.map BC.LftVar.ofOpt) As).fullLifetimes ∪
          Α_d.biUnion (fun o => o.toList.toFinset)) ηs.length
      have hgΓ : ∀ g ∈ gs, g ∉ Γd.live := fun g hg h => hfreshG g hg (by simp [h])
      have hgT : ∀ g ∈ gs, g ∉ T_b.boundLifetimes := fun g hg h => hfreshG g hg (by simp [h])
      have hgf : ∀ g ∈ gs, g ∉ (BC.Ty.adt T (βs'.map BC.LftVar.ofOpt) As).fullLifetimes :=
        fun g hg h => hfreshG g hg (by simp [h])
      have hgΑ : ∀ g ∈ gs, some g ∉ Α_d := fun g hg h => hfreshG g hg
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨some g, h, by simp⟩))
      set Γd' := gs.foldl BC.LftCtx.freshBelow Γd with hΓd'
      have hliveΓd' : ∀ x, BC.LftLive Γd x → BC.LftLive Γd' x := fun x hx =>
        lftCtx_freshBelows_live.mpr (.inl hx)
      have hf' := forgettable_freshBelows hgΓ hndG hgf hgΑ hf
      have hH := hf'.forgetHead hD hw
      simp only [BC.ForgetHead, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
        List.map_id'] at hH
      have hkG : k < (T_d.fieldTypesExists n βs' As (gs.map some)).length := by
        simpa only [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hk
      have hmem := List.getElem_mem hkG
      have hβl' : ∀ β ∈ βs', BC.LftValid Γd' β := fun β hβ => by
        have := hβl β hβ
        rcases β with _ | b
        · trivial
        · exact BC.LftValid_some.mpr (hliveΓd' b (BC.LftValid_some.mp this))
      have hgl : ∀ γ ∈ gs.map some, BC.LftValid Γd' γ := by
        intro γ hγ
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hγ
        exact BC.LftValid_some.mpr (lftCtx_freshBelows_live.mpr (.inr hg))
      have hfw := BC.TypeDecl.fieldTypesExists_wellFormed (n := n) (γs := gs.map some) hD hd hw k hkG
      have hfv := BC.TypeDecl.fieldTypesExists_allLive hβl'
        (BC.Tys.ValidLifetimes.of_forall fun A hA => (hval.2 A hA).mono hliveΓd') n hgl hmem
      have hfn := fieldTypesExists_noEmptyLifetime_eraseLayout hD hd (by simpa using hlenβ) hβn
        hne.2 (by simp [hlenG, hlenη]) (fun γ hγ => by
          obtain ⟨g, -, rfl⟩ := List.mem_map.mp hγ
          simp) hmem
      have hargs' := hargs.withLfts (gs := gs) (by omega) hη hηv
      -- the capture-avoiding instantiation
      have hlenα : T_b.lifetimes.length = αs.length := hargs.1
      have heq : (T_d.fieldTypesExists n (βs'.map fun b => b.bind (T_b.lftArg αs))
            (As.map (BC.Ty.substDecl T_b (αs.map BC.LftVar.ofOpt) τs)) (ηs.map some))[k] =
          (T_d.fieldTypesExists n βs' As (gs.map some))[k].substDecl (withLftsDecl T_b gs)
            ((αs ++ ηs.map some).map BC.LftVar.ofOpt) τs := by
        have hcomp := BC.TypeDecl.fieldTypesExists_substDecl (T_d := withLftsDecl T_b gs)
          (αs := αs ++ ηs.map some) (τs := τs) (n := n) (βs := βs') (υs := As)
          (γs := gs.map some) hD hd (by omega)
        have hβeq : βs'.map (fun b => b.bind ((withLftsDecl T_b gs).lftArg (αs ++ ηs.map some))) =
            βs'.map (fun b => b.bind (T_b.lftArg αs)) := by
          refine List.map_congr_left fun b hb => ?_
          rcases b with _ | x
          · rfl
          · simp only [Option.bind_some]
            exact withLftsDecl_lftArg_old hlenα fun hx => hgΓ x hx (BC.LftValid_some.mp (hβl _ hb))
        have hAeq : As.map (BC.Ty.substDecl (withLftsDecl T_b gs)
              ((αs ++ ηs.map some).map BC.LftVar.ofOpt) τs) =
            As.map (BC.Ty.substDecl T_b (αs.map BC.LftVar.ofOpt) τs) := by
          refine List.map_congr_left fun A hA => BC.Ty.substDecl_congr_lftArg_on (withLftsDecl_typeVars T_b gs) A τs
            fun x hx => ?_
          rw [List.map_append]
          exact withLftsDecl_lftArg_old (by simpa using hlenα) fun hxg => hgf x hxg (by
            simp only [BC.Ty.fullLifetimes]
            exact Finset.mem_union_right _
              (BC.Tys.mem_foldl_fullLifetimes_iff.mpr (.inr ⟨A, hA, hx⟩)))
        have hγeq : (gs.map some).map (fun b => b.bind
              ((withLftsDecl T_b gs).lftArg (αs ++ ηs.map some))) = ηs.map some := by
          refine List.ext_getElem (by simp [hlenG]) fun l h₁ h₂ => ?_
          simp only [List.getElem_map, Option.bind_some]
          have hl : l < gs.length := by simpa using h₁
          have hlη : l < (ηs.map some).length := by simpa using h₂
          rw [withLftsDecl_lftArg_new hlenα hgT hndG hl hlη, List.getElem_map]
        rw [hβeq, hAeq, hγeq] at hcomp
        have := congrArg (fun l => l[k]?) hcomp
        simp only [List.getElem?_map] at this
        rw [List.getElem?_eq_getElem hkG, List.getElem?_eq_getElem hk] at this
        exact (Option.some.inj this).symm
      rw [heq]
      /- `∅` may remain in the layout annotations of the field: fill them by a lifetime not
         bound by the binders, which changes neither the instantiation nor the layout (as in
         `instForgettable_childSources`). -/
      obtain ⟨η, hη⟩ := Infinite.exists_notMem_finset (withLftsDecl T_b gs).boundLifetimes
      have hw' := hfw.fillEmpty hD η
      have he := BC.Ty.eraseLayout_fillEmpty (η := η) hfn
      have hLE : BC.Ty.LayoutEquivalent D
          ((T_d.fieldTypesExists n βs' As (gs.map some))[k].fillEmpty η)
          (T_d.fieldTypesExists n βs' As (gs.map some))[k] :=
        BC.Ty.LayoutEquivalent.of_erase hD hw'.toLayout hfw.toLayout he
          (BC.Ty.eraseAllLfts_mapOptLifetimes _ _)
      have hsub := (hLE.subtypeRecCS hD .regular _ Γd' Α_d hw'.closed hfw.closed hw'.toL
        hfw.toL).1
      have hv' : ((T_d.fieldTypesExists n βs' As (gs.map some))[k].fillEmpty η).ValidLifetimes
          Γd' := by
        rw [← BC.Ty.allValid_eraseLayout_iff, he]
        exact (BC.Ty.allValid_eraseLayout_iff _).mpr hfv
      rw [← BC.Ty.substDecl_fillEmpty hη]
      exact BCValueEndableSource_of_inst ⟨withLftsDecl T_b gs, Γd', hsh.extend hndG hgΓ,
        αs ++ ηs.map some, τs, Α_d, inside, _, hargs',
        .subtype hsub (hH T_d hd n (gs.map some) _ hmem), hw', hv',
        BC.Ty.noEmptyLifetime_fillEmpty η _, rfl⟩
  | lit _ | symbolic _ _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _
  | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | cons _ _ _ _ | bot _
  | fnPtr _ _ _ _ | ifThenElse _ _ _ | variants _ _ _ =>
      simp [BC.Ty.substDecl] at he

/-- What a supertype of a header must offer for EX-live, through the loans that trans-free
    subtyping may wrap around it: at an ADT, an endable (valid, well-formed),
    BC-forgettable or instantiated-forgettable ADT; at a constructor application, generalized
    sources for its components; at a set of variants, generalized sources for the fields of
    each of its variants. -/
def EXQ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime) :
    BC.Ty → Prop
  | .adt T βs τs =>
      (BC.Ty.Endable D Δ.toBC (Γ.kill Alpha) (.adt T βs τs) ∧
        (BC.Ty.adt T βs τs).ValidLifetimes Γv ∧
        (BC.Ty.adt T βs τs).WellFormed D Δ.toBC) ∨
      (∃ (Α : BC.LftSet) (inside : Bool),
        BC.Forgettable D Δ.toBC (Γ.kill Alpha) Α inside (.adt T βs τs)) ∨
      BCValueInstForgettable D Δ Γ Γv Alpha (.adt T βs τs)
  | .cons _ _ _ υs => ∀ k (hk : k < υs.length), BCValueEndableSource D Δ Γ Γv Alpha υs[k]
  | .variants _ _ V => ∀ n υs, BC.Variants.lookup V n = some υs →
      ∀ k (hk : k < υs.length), BCValueEndableSource D Δ Γ Γv Alpha υs[k]
  | .mutLoan _ τ => EXQ D Δ Γ Γv Alpha τ
  | .shrLoan _ τ => EXQ D Δ Γ Γv Alpha τ
  | .resLoan _ _ _ _ f => EXQ D Δ Γ Γv Alpha f
  | _ => True

theorem EXQ_of_endable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} :
    ∀ (τ : BC.Ty), τ.Endable D Δ.toBC (Γ.kill Alpha) → τ.ValidLifetimes Γv →
      τ.WellFormed D Δ.toBC → EXQ D Δ Γ Γv Alpha τ := by
  refine BC.Ty.induct ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit | var | bot | symbolic => intros; simp [EXQ]
  case mutBorrow | shrBorrow | resBorrow | box | tuple | fnPtr | ifThenElse => intros; simp [EXQ]
  case mutLoan =>
    intro α τ ih he hv hw
    have he' : τ.Endable D Δ.toBC (Γ.kill Alpha) := by
      cases he with
      | mutLoan heq h => injection heq with _ hτ; subst hτ; exact h
      | _ => cases ‹_ = _›
    rw [BC.Ty.ValidLifetimes_mutLoan] at hv
    rw [BC.Ty.WellFormed.mutLoan_iff] at hw
    exact ih he' hv.2 hw.1
  case shrLoan =>
    intro α τ ih he hv hw
    have he' : τ.Endable D Δ.toBC (Γ.kill Alpha) := by
      cases he with
      | shrLoan heq h => injection heq with _ hτ; subst hτ; exact h
      | _ => cases ‹_ = _›
    rw [BC.Ty.ValidLifetimes_shrLoan] at hv
    rw [BC.Ty.WellFormed.shrLoan_iff] at hw
    exact ih he' hv.2 hw.1
  case resLoan =>
    intro α p c β f _ _ ihf he hv hw
    have he' : f.Endable D Δ.toBC (Γ.kill Alpha) := by
      cases he with
      | resLoan heq _ h _ => injection heq with _ _ _ _ hf; subst hf; exact h
      | _ => cases ‹_ = _›
    rw [BC.Ty.ValidLifetimes_resLoan] at hv
    rw [BC.Ty.WellFormed.resLoan_iff] at hw
    exact ihf he' hv.2.2.2.2 hw.2.2.2.2.1
  case adt =>
    intro T βs τs _ he hv hw
    exact .inl ⟨he, hv, hw⟩
  case cons =>
    intro T n τs υs _ _ he hv _
    have he' := BC.Ty.Endable_cons.mp he
    rw [BC.Ty.ValidLifetimes_cons] at hv
    intro k hk
    exact .inl ⟨∅, _, .reflOld rfl, he' _ (List.getElem_mem hk), hv _ (List.getElem_mem hk)⟩
  case variants =>
    intro T τs V _ _ he hv _
    have he' : ∀ n υs, BC.Variants.lookup V n = some υs →
        ∀ k (hk : k < υs.length), υs[k].Endable D Δ.toBC (Γ.kill Alpha) := by
      cases he with
      | variants heq h => injection heq with _ _ hV; subst hV; exact h
      | _ => cases ‹_ = _›
    rw [BC.Ty.ValidLifetimes_variants] at hv
    intro n υs hn k hk
    exact .inl ⟨∅, _, .reflOld rfl, he' n υs hn k hk,
      hv υs (BC.Variants.lookup_mem hn) _ (List.getElem_mem hk)⟩

theorem EXQ_of_forgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ (τ : BC.Ty) {Α : BC.LftSet} {inside : Bool}, τ.WellFormed D Δ.toBC →
      BC.Forgettable D Δ.toBC (Γ.kill Alpha) Α inside τ → EXQ D Δ Γ Γv Alpha τ := by
  refine BC.Ty.induct ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit | var | bot | symbolic => intros; simp [EXQ]
  case mutBorrow | shrBorrow | resBorrow | box | tuple | fnPtr | ifThenElse => intros; simp [EXQ]
  case mutLoan =>
    intro α τ ih Α inside hw hf
    have hH := hf.forgetHead hD hw
    simp only [BC.ForgetHead] at hH
    rw [BC.Ty.WellFormed.mutLoan_iff] at hw
    exact ih hw.1 hH.2.1
  case shrLoan =>
    intro α τ ih Α inside hw hf
    have hH := hf.forgetHead hD hw
    simp only [BC.ForgetHead] at hH
    rw [BC.Ty.WellFormed.shrLoan_iff] at hw
    exact ih hw.1 hH.2.1
  case resLoan =>
    intro α p c β f _ _ ihf Α inside hw hf
    have hH := hf.forgetHead hD hw
    simp only [BC.ForgetHead] at hH
    rw [BC.Ty.WellFormed.resLoan_iff] at hw
    exact ihf hw.2.2.2.2.1 hH.2.2.1
  case adt =>
    intro T βs τs _ Α inside _ hf
    exact .inr (.inl ⟨Α, inside, hf⟩)
  case cons =>
    intro T n τs υs _ _ Α inside hw hf
    have hH := hf.forgetHead hD hw
    simp only [BC.ForgetHead] at hH
    intro k hk
    exact .inr (.inl ⟨_, _, hH _ (List.getElem_mem hk)⟩)
  case variants =>
    intro T τs V _ _ Α inside hw hf
    have hH := hf.forgetHead hD hw
    simp only [BC.ForgetHead] at hH
    intro n υs hn k hk
    exact .inr (.inl ⟨_, _, hH υs (BC.Variants.lookup_mem hn) _ (List.getElem_mem hk)⟩)

theorem EXQ_of_instG {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} (hD : D.WellFormed) {τ : BC.Ty}
    (hinst : BCValueInstForgettable D Δ Γ Γv Alpha τ) : EXQ D Δ Γ Γv Alpha τ := by
  obtain ⟨T_b, Γd, hsh, αs, τs, Α_d, inside, f, hargs, hf, hw, hv, hn, rfl⟩ := hinst
  revert Α_d inside
  induction f using BC.Ty.induct with
  | var a =>
      intro Α_d inside hf
      have hH := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hH
      obtain ⟨hend, hlive, hw'⟩ := hargs.tyVar hsh.nodup hH
      simp only [BC.Ty.substDecl]
      exact EXQ_of_endable _ hend hlive hw'
  | mutLoan α f₀ ih =>
      intro Α_d inside hf
      have hH := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hH
      rw [BC.Ty.WellFormed.mutLoan_iff] at hw
      rw [BC.Ty.ValidLifetimes_mutLoan] at hv
      simp only [BC.Ty.noEmptyLifetime] at hn
      simp only [BC.Ty.substDecl, EXQ]
      exact ih hw.1 hv.2 hn.2 _ _ hH.2.1
  | shrLoan α f₀ ih =>
      intro Α_d inside hf
      have hH := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hH
      rw [BC.Ty.WellFormed.shrLoan_iff] at hw
      rw [BC.Ty.ValidLifetimes_shrLoan] at hv
      simp only [BC.Ty.noEmptyLifetime] at hn
      simp only [BC.Ty.substDecl, EXQ]
      exact ih hw.1 hv.2 hn.2 _ _ hH.2.1
  | resLoan α p c β fut _ _ ihf =>
      intro Α_d inside hf
      have hH := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hH
      rw [BC.Ty.WellFormed.resLoan_iff] at hw
      rw [BC.Ty.ValidLifetimes_resLoan] at hv
      simp only [BC.Ty.noEmptyLifetime] at hn
      simp only [BC.Ty.substDecl, EXQ]
      exact ihf hw.2.2.2.2.1 hv.2.2.2.2 hn.2.2.2.2 _ _ hH.2.2.1
  | adt U βs As _ =>
      intro Α_d inside hf
      simp only [BC.Ty.substDecl, EXQ]
      exact .inr (.inr ⟨T_b, Γd, hsh, αs, τs, Α_d, inside, _, hargs, hf, hw, hv, hn,
        by simp [BC.Ty.substDecl]⟩)
  | cons U m As fs _ _ =>
      intro Α_d inside hf
      have hH := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hH
      obtain ⟨-, -, hwfs⟩ := BC.Ty.WellFormed.cons_iff.mp hw
      rw [BC.Ty.ValidLifetimes_cons] at hv
      simp only [BC.Ty.noEmptyLifetime] at hn
      simp only [BC.Ty.substDecl, EXQ]
      intro k hk
      have hk' : k < fs.length := by simpa only [List.length_map] using hk
      rw [List.getElem_map]
      have hmem := List.getElem_mem hk'
      exact BCValueEndableSource_of_inst ⟨T_b, Γd, hsh, αs, τs, _, _, _, hargs, hH _ hmem,
        hwfs _ hmem, hv _ hmem, hn.2 _ hmem, rfl⟩
  | variants U As W _ _ =>
      intro Α_d inside hf
      have hH := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hH
      have hwfs := hw.variants_inv.2
      rw [BC.Ty.ValidLifetimes_variants] at hv
      simp only [BC.Ty.noEmptyLifetime] at hn
      rw [BC.Ty.substDecl_variants]
      simp only [EXQ]
      intro m υs hm k hk
      obtain ⟨ws, hws, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hm
      have hk' : k < ws.length := by simpa only [List.length_map] using hk
      rw [List.getElem_map]
      have hmem := List.getElem_mem hk'
      have hwmem := BC.Variants.lookup_mem hws
      exact BCValueEndableSource_of_inst ⟨T_b, Γd, hsh, αs, τs, _, _, _, hargs,
        hH ws hwmem _ hmem, hwfs m ws hws k hk', hv ws hwmem _ hmem, hn.2 ws hwmem _ hmem, rfl⟩
  | lit _ | symbolic _ _ | bot _ _ | mutBorrow _ _ _ _ _ | shrBorrow _ _ _ | resBorrow _ _ _ _ _ _
  | box _ _ | tuple _ _ | fnPtr _ | ifThenElse _ _ _ _ _ =>
      intros
      simp [BC.Ty.substDecl, EXQ]

/-- EX-live at an ADT supertype of the header offering `EXQ` (the base of the recursion). -/
theorem EXLive_base {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl}
    {n k : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty} {ηs : List Lifetime}
    (hw : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC)
    (hq : EXQ D Δ Γ Γv Alpha (.adt T (αs.map BC.LftVar.ofOpt) τs))
    (hd : D.HasTypeDecl T T_d) (hlenη : ηs.length = (T_d.ctorExists n).length)
    (hη : ∀ η ∈ ηs, ¬ BC.LftDead (Γ.kill Alpha) (some η))
    (hηv : ∀ η ∈ ηs, BC.LftLive Γv η)
    (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    BCValueEndableSource D Δ Γ Γv Alpha (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
  have hτlc : BC.Tys.ClosedIn [] τs := (BC.Ty.WellFormed.closed _ hw).2
  rcases hq with ⟨he, hv, -⟩ | ⟨Α, inside, hf⟩ | hi
  · rw [← coeLft_eq_map] at hw he hv
    exact EXLive_of_endable hD hd hw.toL hτlc he hv hlenη hη hηv hk
  · rw [← coeLft_eq_map] at hw hf
    exact (EX_of_forgettable hD hd hw.toL hτlc hf hk)
  · exact EXLive_of_instG_adt hD hi hd hlenη hη hηv hk

/-- The conclusion of the trans-free recursion, as a definition so that `intros` stops there. -/
def EXGoal (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime)
    (T : String) (αs : List (Option Lifetime)) (τs : List BC.Ty) (target : BC.Ty) : Prop :=
  (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC →
  EXQ D Δ Γ Γv Alpha target →
  ∀ {T_d : BC.TypeDecl} {n k : Nat} {ηs : List Lifetime}, D.HasTypeDecl T T_d →
    ηs.length = (T_d.ctorExists n).length →
    (∀ η ∈ ηs, ¬ BC.LftDead (Γ.kill Alpha) (some η)) → (∀ η ∈ ηs, BC.LftLive Γv η) →
    (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) →
    BCValueEndableSource D Δ Γ Γv Alpha (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- **EX-live along trans-free subtyping** from the header: Subtype-Adt (field types compare by
    `BC.TypeDecl.fieldTypes_subtype`, at any existentials), the structure rules (no
    existentials), the loan-wrapping rules (recursion), Subtype-Bot and
    Subtype-MutableLoan-RightForget (the header is forgettable). -/
theorem EXLive_of_subtypeTF {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} (hD : D.WellFormed) {Α : BC.LftSet} {source target : BC.Ty}
    (hsub : BC.SubtypeTF D Δ.toBC (Γ.kill Alpha) Α source target) :
    ∀ (T : String) (αs : List (Option Lifetime)) (τs : List BC.Ty),
      source = .adt T (αs.map BC.LftVar.ofOpt) τs → EXGoal D Δ Γ Γv Alpha T αs τs target := by
  refine BC.SubtypeTF.rec
    (motive_1 := fun ctx _ source target _ =>
      ctx = Γ.kill Alpha → ∀ (T : String) (αs : List (Option Lifetime)) (τs : List BC.Ty),
        source = .adt T (αs.map BC.LftVar.ofOpt) τs → EXGoal D Δ Γ Γv Alpha T αs τs target)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot ?mutBorrowDeadRight ?shrBorrowDeadRight
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?variants ?consVariants ?variantsAdt ?adtVariants ?variantsStruct
    ?variantsCons ?covariant ?contravariant ?invariant hsub rfl
  case refl =>
    intro Γ₀ Α₀ v₀ τ he _ T αs τs hs hw hq T_d n k ηs hd hlenη hη hηv hk
    subst he hs
    exact EXLive_base hD hw hq hd hlenη hη hηv hk
  case literalValue | symbolicElim | symbolicSubtype | ifThenElse | symbolicLeft | mutBorrow
    | shrBorrow | mutLoan | shrLoan | resLoan | resBorrow | resLoanLeft | resBorrowLeft
    | shrLoanSubsumed | box | tuple | mutLoanDeadLeft | shrLoanDeadLeft | cons | consAdt | fnPtr
    | variants | consVariants | variantsAdt | variantsStruct | variantsCons =>
    intros
    subst_vars
    contradiction
  case bot =>
    intro Γ₀ Α₀ v₀ v₁ τ τ_b h₀ _ hf _ _ hctx T αs τs hs hw _ T_d n k ηs hd _ _ _ hk
    subst hctx h₀ hs
    have hτlc : BC.Tys.ClosedIn [] τs := (BC.Ty.WellFormed.closed _ hw).2
    rw [← coeLft_eq_map] at hw hf
    exact (EX_of_forgettable hD hd hw.toL hτlc hf hk)
  case mutBorrowDeadRight =>
    intro Γ₀ Α₀ v₀ v₁ α τ_p τ_c _ _ hf _ _ hctx T αs τs hs hw _ T_d n k ηs hd _ _ _ hk
    subst hctx hs
    have hτlc : BC.Tys.ClosedIn [] τs := (BC.Ty.WellFormed.closed _ hw).2
    rw [← coeLft_eq_map] at hw hf
    exact (EX_of_forgettable hD hd hw.toL hτlc hf hk)
  case shrBorrowDeadRight =>
    intro Γ₀ Α₀ v₀ v₁ α τ _ _ hf _ hctx T αs τs hs hw _ T_d n k ηs hd _ _ _ hk
    subst hctx hs
    have hτlc : BC.Tys.ClosedIn [] τs := (BC.Ty.WellFormed.closed _ hw).2
    rw [← coeLft_eq_map] at hw hf
    exact (EX_of_forgettable hD hd hw.toL hτlc hf hk)
  case mutLoanRightForget =>
    intro Γ₀ Α₀ v₀ v₁ α τ τ' h₀ _ _ hf _ hctx T αs τs hs hw _ T_d n k ηs hd _ _ _ hk
    subst hctx h₀ hs
    have hτlc : BC.Tys.ClosedIn [] τs := (BC.Ty.WellFormed.closed _ hw).2
    rw [← coeLft_eq_map] at hw hf
    exact (EX_of_forgettable hD hd hw.toL hτlc hf hk)
  case mutLoanRight =>
    intro Γ₀ Α₀ v₀ v₁ α τ τ' h₀ h₁ _ ih hctx T αs τs hs hw hq
    subst h₀ h₁
    exact ih hctx T αs τs hs hw hq
  case shrLoanRight =>
    intro Γ₀ Α₀ v₀ v₁ α τ τ' h₀ h₁ _ ih hctx T αs τs hs hw hq
    subst h₀ h₁
    exact ih hctx T αs τs hs hw hq
  case resLoanRight =>
    intro Γ₀ Α₀ v₀ v₁ α β τ_p τ_c τ_f h₁ _ _ _ _ _ _ ih hctx T αs τs hs hw hq
    subst h₁
    exact ih hctx T αs τs hs hw hq
  case resBorrowRight =>
    intro Γ₀ Α₀ v₀ v₁ α β τ_p τ_f h₁ _ _ ih hctx T αs τs hs hw _
    exact ih hctx T αs τs hs hw trivial
  case adt =>
    intro Γ₀ Α₀ v₀ v₁ T T_d αs αs' τs τs' hsource htarget hdB hlenα hlft hlenτ hargsTF hcall
      hwTa hwSa _ hctx T₁ αs₁ τs₁ hs hw hq T_d' n k ηs hd hlenη hη hηv hk
    subst hctx htarget
    rw [hsource] at hs
    injection hs with hT hαs hτs
    subst hT hτs
    obtain rfl : αs = αs₁ := List.map_injective_iff.mpr (fun _ _ h => BC.LftVar.ofOpt_inj.mp h) hαs
    obtain rfl := hdB.unique hd
    subst hsource
    have hargs : ∀ j (hj : j < τs.length),
        BC.SubtypeV D Δ.toBC (Γ.kill Alpha) (T_d.tyVarVariance j) τs[j]
          (τs'[j]'(hlenτ ▸ hj)) :=
      fun j hj => (hargsTF j hj).toSubtypeV
    have hview : BC.Subtype D Δ.toBC (Γ.kill Alpha) Α₀
        (.adt T (αs.map BC.LftVar.ofOpt) τs) (.adt T (αs'.map BC.LftVar.ofOpt) τs') :=
      (BC.SubtypeTF.adt rfl rfl hdB hlenα hlft hlenτ hargsTF hcall hwTa hwSa).toSubtype
    have hwT := hview.wf_fwd hD hw
    obtain ⟨⟨T_dw, hdw, _, hlenτd⟩, hargsWf⟩ := BC.Ty.WellFormed.adt_iff.mp hw
    obtain rfl := hdB.unique hdw
    obtain ⟨⟨T_dw', hdw', _, hlenτd'⟩, hargsWf'⟩ := BC.Ty.WellFormed.adt_iff.mp hwT
    obtain rfl := hdB.unique hdw'
    have hok : BC.SubstWfOk D T_d Δ.toBC τs τs' :=
      ⟨hD, hlenτd, hlenτd', fun v hv => (hargsWf.1 v hv).toL, fun v hv => (hargsWf'.1 v hv).toL,
        List.ext_getElem (by simpa using hlenτ) (fun j h₀ h₁ => by
          simp only [List.length_map] at h₀ h₁
          simp only [List.getElem_map]
          exact (hargs j h₀).toShape),
        fun v hv => BC.Ty.WellFormed.closed _ (hargsWf.1 v hv),
        fun v hv => BC.Ty.WellFormed.closed _ (hargsWf'.1 v hv)⟩
    have hargsM : ∀ j (hj : j < τs.length), BC.SubtypeMV D Δ.toBC (Γ.kill Alpha)
        (T_d.adtMode j .regular) (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj)) := by
      intro j hj
      unfold BC.TypeDecl.adtMode
      split
      · exact hcall j hj ‹_›
      · exact hargs j hj
    have hk' : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length := by
      simpa only [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hk
    exact BCValueEndableSource_mono
      (BC.TypeDecl.fieldTypesExists_subtype (Α := ∅) (hD.consistent hdB) (hD.wfVarianceCond hdB)
        (hD.wellFormedCtors hdB) (hD.wfCall hdB) hok hlenα hlft hlenτ hargsM hargsWf.1 hargsWf'.1
        (γs := ηs.map some) k hk)
      (EXLive_base hD hwT hq hdB hlenη hη hηv hk')
  case adtStruct =>
    intro Γ₀ Α₀ v₀ v₁ T T_d αs τs τs' υs τf _ hsource htarget hdB hlenα hone hex hlenτ hcompat
      hτf hlenυ hcomponents _ _ _ hctx T₁ αs₁ τs₁ hs hw hq T_d' n k ηs hd hlenη hη hηv hk
    subst hctx htarget
    rw [hsource] at hs
    injection hs with hT hαs hτs
    subst hT hτs
    obtain rfl : αs = αs₁ := List.map_injective_iff.mpr (fun _ _ h => BC.LftVar.ofOpt_inj.mp h) hαs
    obtain rfl := hdB.unique hd
    by_cases hn0 : n = 0
    · subst hn0
      have hηs : ηs = [] := List.length_eq_zero_iff.mp (by rw [hlenη, hex]; rfl)
      subst hηs
      rw [List.map_nil, BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] at hk
      simp only [List.map_nil, BC.TypeDecl.fieldTypes_of_ctorExists_nil hex]
      subst hτf
      have hkυ : k < υs.length := by omega
      exact BCValueEndableSource_mono (hcomponents k (by simpa using hk)).toSubtype (hq k hkυ)
    · have hnil : T_d.fieldTypesExists n αs τs (ηs.map some) = [] := by
        simp [BC.TypeDecl.fieldTypesExists_eq_substDecl, BC.TypeDecl.ctor,
          List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega)]
      rw [hnil] at hk
      exact absurd hk (by simp)
  case adtStructAdt =>
    intro Γ₀ Α₀ v₀ v₁ T T_d αs αs' τs τs' hlenTV hsource htarget hdB hone hex hlenα hlenα' hlenτ
      hcompat hwT hfields _ _ hctx T₁ αs₁ τs₁ hs hw hq T_d' n k ηs hd hlenη hη hηv hk
    subst hctx htarget
    rw [hsource] at hs
    injection hs with hT hαs hτs
    subst hT hτs
    obtain rfl : αs = αs₁ := List.map_injective_iff.mpr (fun _ _ h => BC.LftVar.ofOpt_inj.mp h) hαs
    obtain rfl := hdB.unique hd
    by_cases hn0 : n = 0
    · subst hn0
      have hηs : ηs = [] := List.length_eq_zero_iff.mp (by rw [hlenη, hex]; rfl)
      subst hηs
      have hwT' : (BC.Ty.adt T (αs'.map BC.LftVar.ofOpt) τs').WellFormed D Δ.toBC :=
        ((BC.SubtypeTF.adtStructAdt hlenTV rfl rfl hdB hone hex hlenα hlenα' hlenτ hcompat hwT
          hfields ‹_›).toSubtype (Α := Α₀)).wf_fwd hD hw
      rw [List.map_nil, BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] at hk
      simp only [List.map_nil, BC.TypeDecl.fieldTypes_of_ctorExists_nil hex]
      have hk' : k < (T_d.fieldTypesExists 0 αs' τs' (([] : List Lifetime).map some)).length := by
        simpa only [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl,
          List.length_map] using hk
      have hsrc := EXLive_base hD hwT' hq hdB (by rw [hex]) (by simp) (by simp) hk'
      simp only [List.map_nil, BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] at hsrc
      exact BCValueEndableSource_mono (hfields k hk).toSubtype hsrc
    · have hnil : T_d.fieldTypesExists n αs τs (ηs.map some) = [] := by
        simp [BC.TypeDecl.fieldTypesExists_eq_substDecl, BC.TypeDecl.ctor,
          List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega)]
      rw [hnil] at hk
      exact absurd hk (by simp)
  case adtVariants =>
    intro Γ₀ Α₀ v₀ v₁ T T_d αs τs τs' υs' V' hsource htarget _ hdB _ hex hlook hlen hcomponents _
      hctx T₁ αs₁ τs₁ hs _ hq T_d' n k ηs hd hlenη _ _ hk
    subst hctx htarget
    rw [hsource] at hs
    injection hs with hT hαs hτs
    subst hT hτs
    obtain rfl : αs = αs₁ := List.map_injective_iff.mpr (fun _ _ h => BC.LftVar.ofOpt_inj.mp h) hαs
    obtain rfl := hdB.unique hd
    by_cases hn0 : n = 0
    · subst hn0
      have hηs : ηs = [] := List.length_eq_zero_iff.mp (by rw [hlenη, hex]; rfl)
      subst hηs
      rw [List.map_nil, BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] at hk
      simp only [List.map_nil, BC.TypeDecl.fieldTypes_of_ctorExists_nil hex]
      have hkυ : k < υs'.length := hlen ▸ hk
      exact BCValueEndableSource_mono (hcomponents k hk).toSubtype (hq 0 υs' hlook k hkυ)
    · have hnil : T_d.fieldTypesExists n αs τs (ηs.map some) = [] := by
        simp [BC.TypeDecl.fieldTypesExists_eq_substDecl, BC.TypeDecl.ctor,
          List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega)]
      rw [hnil] at hk
      exact absurd hk (by simp)
  case covariant | contravariant | invariant => intros; trivial

/-- **EX-live** (`reports/bc3-inv-p9-deadex.md` §3, cases 1–5): for every generalized endable
    source of a well-formed header, every declared field type at existentials that are not dead
    and valid has a generalized endable source. -/
theorem EXLive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : BC.LftCtx} {Alpha : Finset Lifetime}
    (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl} {n k : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {ηs : List Lifetime}
    (hd : D.HasTypeDecl T T_d)
    (hw : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC)
    (hsrc : BCValueEndableSource D Δ Γ Γv Alpha (.adt T (αs.map BC.LftVar.ofOpt) τs))
    (hlenη : ηs.length = (T_d.ctorExists n).length)
    (hη : ∀ η ∈ ηs, ¬ BC.LftDead (Γ.kill Alpha) (some η))
    (hηv : ∀ η ∈ ηs, BC.LftLive Γv η)
    (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    BCValueEndableSource D Δ Γ Γv Alpha (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
  have hcl := BC.Ty.WellFormed.closed _ hw
  rcases hsrc with ⟨Α, τ', hs, he, hl⟩ | ⟨Α, inside, hf⟩ | ⟨Α, τ', hs, hi⟩
  · have htc := (hs.closed_iff hD).mp hcl
    have hwτ' : τ'.WellFormed D Δ.toBC :=
      BC.Ty.WellFormed.iff_closed_L.mpr ⟨htc, (hs.wellFormedL_iff hD).mp hw.toL⟩
    exact EXLive_of_subtypeTF hD (hs.toTransFreeRec hD hw hcl htc) T αs τs rfl hw
      (EXQ_of_endable τ' he hl hwτ') hd hlenη hη hηv hk
  · exact EXLive_base hD hw (.inr (.inl ⟨Α, inside, hf⟩)) hd hlenη hη hηv hk
  · have htc := (hs.closed_iff hD).mp hcl
    exact EXLive_of_subtypeTF hD (hs.toTransFreeRec hD hw hcl htc) T αs τs rfl hw
      (EXQ_of_instG hD hi) hd hlenη hη hηv hk

end BorrowCheck.LLBCA

end
