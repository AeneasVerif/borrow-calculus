/-
  BorrowCheck.BC.Proofs.ExpandAnnotations — an expansion is the structural expansion
  up to its layout annotations, and is reached from it by `Reorg-Subtype`.

  `Expand-FnPtr` only chooses its opening lifetimes `β⃗` fresh for `lifetimes(τ)`, which
  ignores the layout annotations: closing back at `β⃗` may capture occurrences of `β⃗` in
  the layout annotations of the components, so an expansion need not be the structural
  one (`Ty.expandFn`). It only differs from it inside the layout annotations: the two
  have the same erasures (`Ty.Expand.erase_eq`), hence are layout equivalent, and
  `Reorg-Subtype` reorganizes the structural expansion of an environment into any of its
  expansions (`Env.Expand.reorg_expandFn`). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.AnnotationEquivalenceCore
public import BorrowCheck.BC.Proofs.ExpandSubtyping
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.EvalStatement
public import BorrowCheck.BC.Proofs.LayoutEquivalent
public import BorrowCheck.BC.Proofs.HR.WellFormedV
public import BorrowCheck.BC.Proofs.EnvLegacy
public import BorrowCheck.BC.Proofs.VariantsCompat

@[expose] public section

namespace BorrowCheck.BC

/-- A component of a function pointer has none of its lifetimes. -/
private theorem fnPtr_component_lifetimes {n : Nat} {C : List LftVarConstraint}
    {τs : List Ty} {τ₀ : Ty} {x : Lifetime}
    (hx : x ∉ (Ty.fnPtr n C τs τ₀).lifetimes) :
    (∀ k (hk : k < τs.length), x ∉ τs[k].lifetimes) ∧ x ∉ τ₀.lifetimes := by
  refine ⟨fun k hk hm => hx ?_, fun hm => hx ?_⟩
  · simp only [Ty.lifetimes, Finset.mem_union]
    exact Or.inl (Or.inr (Tys.mem_foldl_lifetimes (List.getElem_mem hk) hm))
  · simp only [Ty.lifetimes, Finset.mem_union]
    exact Or.inr hm

/-- Closing back the opened structural expansion of an erased component at lifetimes
    fresh for its lifetimes gives back its erased structural expansion. -/
private theorem closeBody_eraseLayout_open {s : SymbolicId} {b : Bool} {βs : List Lifetime}
    (hnd : βs.Nodup) {τ : Ty} (h : ∀ β ∈ βs, β ∉ τ.lifetimes) :
    ((τ.expandFn s b).eraseLayout.open (βs.map some)).close βs =
      (τ.expandFn s b).eraseLayout :=
  Ty.closeBody_openBody hnd fun β hβ hm =>
    h β hβ (Ty.lifetimes_expand s b τ β (Ty.fullLifetimes_eraseLayout _ β hm))

/-- The image of the expanded fields of a set of variants under `g`, along pointwise
    premises relating `V` and `V'`. -/
private theorem variants_map_expand_aux {V V' : List (Option (List Ty))} {f g : Ty → Ty}
    (hV : V.length = V'.length)
    (hnone : ∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none)
    (hlenυ : ∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
      υs.length = υs'.length)
    (h : ∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
      ∀ k (hk : k < υs.length) (hk' : k < υs'.length), g υs'[k] = g (f υs[k])) :
    V'.map (Option.map (List.map g)) =
      (V.map (Option.map (List.map f))).map (Option.map (List.map g)) := by
  refine Variants.map_optMap_eq_of_pointwise (by simp [hV]) (fun n => ?_)
    (fun n υs' ws h' hw => ?_) (fun n υs' ws h' hw k hk hk' => ?_)
  · rw [Variants.lookup_map_optMap_eq_none]
    exact (hnone n).symm
  · obtain ⟨υs, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hw
    simpa using (hlenυ n υs υs' ⟨h₀, h'⟩).symm
  · obtain ⟨υs, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hw
    simp only [List.getElem_map]
    exact h n υs υs' ⟨h₀, h'⟩ k (by simpa using hk') hk

/-- **An expansion has the erasures of the structural expansion**: it only differs from
    it inside its layout annotations. -/
theorem Ty.Expand.erase_eq {s : SymbolicId} {b : Bool} {τ τ' : Ty}
    (h : Ty.Expand s b τ τ') :
    τ'.eraseLayout = (τ.expandFn s b).eraseLayout ∧
      τ'.eraseAllLfts = (τ.expandFn s b).eraseAllLfts := by
  induction h with
  | lit h h' => subst h h'; simp only [Ty.expandFn, and_self]
  | var h h' => subst h h'; simp only [Ty.expandFn, and_self]
  | symbolic h h' => subst h h'; simp only [Ty.expandFn, and_self]
  | bot h h' => subst h h'; simp only [Ty.expandFn, and_self]
  | tuple h h' hlen _ ih =>
      subst h h'
      simp only [Ty.expandFn, Ty.eraseLayout, Ty.eraseAllLfts, Ty.tuple.injEq,
        List.map_map]
      refine ⟨List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_,
        List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_⟩
      · simpa using (ih i (by simpa using h₂)).1
      · simpa using (ih i (by simpa using h₂)).2
  | mutBorrow h h' _ _ ihp ihc =>
      subst h h'
      simp only [Ty.expandFn, Ty.eraseLayout, Ty.eraseAllLfts, ihp.1, ihc.1, ihp.2,
        ihc.2, and_self]
  | shrBorrow h h' _ ih =>
      subst h h'
      simp only [Ty.expandFn, Ty.eraseLayout, Ty.eraseAllLfts, ih.1, ih.2, and_self]
  | resBorrow h h' _ _ ihp ihf =>
      subst h h'
      simp only [Ty.expandFn, Ty.eraseLayout, Ty.eraseAllLfts, ihp.1, ihf.1, ihp.2,
        ihf.2, and_self]
  | box h h' _ ih =>
      subst h h'
      simp only [Ty.expandFn, Ty.eraseLayout, Ty.eraseAllLfts, ih.1, ih.2, and_self]
  | adt h h' hlen _ ih =>
      subst h h'
      simp only [Ty.expandFn, Ty.eraseLayout, Ty.eraseAllLfts, Ty.adt.injEq,
        List.map_map, true_and]
      refine ⟨List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_,
        List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_⟩
      · simpa using (ih i (by simpa using h₂)).1
      · simpa using (ih i (by simpa using h₂)).2
  | cons h h' hlen _ ih =>
      subst h h'
      simp only [Ty.expandFn, Ty.eraseLayout, Ty.eraseAllLfts, Ty.cons.injEq,
        List.map_map, true_and]
      refine ⟨List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_,
        List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_⟩
      · simpa using (ih i (by simpa using h₂)).1
      · simpa using (ih i (by simpa using h₂)).2
  | mutLoan h h' _ ih =>
      subst h h'
      simp only [Ty.expandFn, Ty.eraseLayout, Ty.eraseAllLfts, ih.1, ih.2, and_self]
  | shrLoan h h' _ ih =>
      subst h h'
      simp only [Ty.expandFn, Ty.eraseLayout, Ty.eraseAllLfts, ih.1, ih.2, and_self]
  | resLoan h h' _ _ _ ihp ihc ihf =>
      subst h h'
      simp only [Ty.expandFn, Ty.eraseLayout, Ty.eraseAllLfts, ihp.1, ihc.1, ihf.1,
        ihp.2, ihc.2, ihf.2, and_self]
  | @fnPtr τ τ' n C τs τs' τs'' τ₀ τ'₀ τ''₀ βs h h' hfresh hlen hlen' _ hclose _ hclose₀
      ihs ih =>
      subst h h'
      have hnot : ∀ β ∈ βs, β ∉ (Ty.fnPtr n C τs τ₀).lifetimes := fun β hβ hm =>
        hfresh.not_mem hβ hm
      have hnd := hfresh.2.1
      have hfs : ∀ k (hk : k < τs.length), ∀ β ∈ βs, β ∉ τs[k].lifetimes :=
        fun k hk β hβ => (fnPtr_component_lifetimes (hnot β hβ)).1 k hk
      have hf₀ : ∀ β ∈ βs, β ∉ τ₀.lifetimes :=
        fun β hβ => (fnPtr_component_lifetimes (hnot β hβ)).2
      have hcomp : ∀ (X X' X'' : Ty), (∀ β ∈ βs, β ∉ X.lifetimes) →
          X' = X''.close βs →
          X''.eraseLayout = ((X.open (βs.map some)).expandFn s b).eraseLayout ∧
            X''.eraseAllLfts = ((X.open (βs.map some)).expandFn s b).eraseAllLfts →
          X'.eraseLayout = (X.expandFn s b).eraseLayout ∧
            X'.eraseAllLfts = (X.expandFn s b).eraseAllLfts := by
        intro X X' X'' hX hX' ihX
        subst hX'
        rw [Ty.openLft_expand] at ihX
        refine ⟨?_, ?_⟩
        · rw [Ty.eraseLayout_closeLft, ihX.1, Ty.eraseLayout_openLft]
          exact closeBody_eraseLayout_open hnd hX
        · rw [Ty.eraseAllLfts_closeLft, ihX.2,
            Ty.eraseAllLfts_openLft]
      have hk : ∀ k (hk : k < τs.length),
          τs'[k].eraseLayout = (τs[k].expandFn s b).eraseLayout ∧
            τs'[k].eraseAllLfts = (τs[k].expandFn s b).eraseAllLfts :=
        fun k hk => hcomp _ _ _ (hfs k hk) (hclose k hk) (ihs k hk)
      have h₀ := hcomp _ _ _ hf₀ hclose₀ ih
      simp only [Ty.expandFn, Ty.eraseLayout, Ty.eraseAllLfts, Ty.fnPtr.injEq,
        List.map_map, true_and, h₀.1, h₀.2, and_true]
      refine ⟨List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_,
        List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_⟩
      · simpa using (hk i (by simpa using h₂)).1
      · simpa using (hk i (by simpa using h₂)).2
  | ifThenElseTrue h hb _ ih =>
      subst h hb
      simpa only [Ty.expandFn, ↓reduceIte] using ih
  | ifThenElseFalse h hb _ ih =>
      subst h hb
      simpa only [Ty.expandFn, ↓reduceIte, Bool.false_eq_true] using ih
  | ifThenElseOther h hs h' _ _ ih₀ ih₁ =>
      subst h h'
      simp only [Ty.expandFn, hs, ↓reduceIte, Ty.eraseLayout, Ty.eraseAllLfts,
        ih₀.1, ih₁.1, ih₀.2, ih₁.2, and_self]
  | variants h h' hV hnone hlenυ _ ih =>
      subst h h'
      rw [Ty.expandFn_variants, Ty.eraseLayout_variants, Ty.eraseLayout_variants,
        Ty.eraseAllLfts_variants, Ty.eraseAllLfts_variants,
        variants_map_expand_aux hV hnone hlenυ (fun n υs υs' hn k hk hk' => (ih n υs υs' hn k hk
            hk').1),
        variants_map_expand_aux hV hnone hlenυ (fun n υs υs' hn k hk hk' => (ih n υs υs' hn k hk
            hk').2)]
      exact ⟨rfl, rfl⟩

/-- **An expansion keeps a type closed**: it only closes back the lifetimes it opened. -/
theorem Ty.Expand.closed {s : SymbolicId} {b : Bool} {τ τ' : Ty}
    (h : Ty.Expand s b τ τ') : τ.Closed → τ'.Closed := by
  induction h with
  | lit h h' => subst h h'; exact id
  | var h h' => subst h h'; exact id
  | symbolic h h' => subst h h'; exact id
  | bot h h' => subst h h'; exact id
  | tuple h h' hlen _ ih =>
      subst h h'
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff,
        List.forall_mem_iff_forall_getElem]
      intro hc i hi
      exact ih i (by omega) (hc i (by omega))
  | adt h h' hlen _ ih =>
      subst h h'
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff,
        List.forall_mem_iff_forall_getElem]
      intro hc
      exact ⟨hc.1, fun i hi => ih i (by omega) (hc.2 i (by omega))⟩
  | cons h h' hlen _ ih =>
      subst h h'
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff,
        List.forall_mem_iff_forall_getElem]
      intro hc
      exact ⟨hc.1, fun i hi => ih i (by omega) (hc.2 i (by omega))⟩
  | mutBorrow h h' _ _ ihp ihc =>
      subst h h'
      simp only [Ty.Closed, Ty.ClosedIn] at ihp ihc ⊢
      exact fun hc => ⟨hc.1, ihp hc.2.1, ihc hc.2.2⟩
  | shrBorrow h h' _ ih =>
      subst h h'
      simp only [Ty.Closed, Ty.ClosedIn] at ih ⊢
      exact fun hc => ⟨hc.1, ih hc.2⟩
  | resBorrow h h' _ _ ihp ihf =>
      subst h h'
      simp only [Ty.Closed, Ty.ClosedIn] at ihp ihf ⊢
      exact fun hc => ⟨hc.1, ihp hc.2.1, hc.2.2.1, ihf hc.2.2.2⟩
  | box h h' _ ih =>
      subst h h'
      simp only [Ty.Closed, Ty.ClosedIn] at ih ⊢
      exact ih
  | mutLoan h h' _ ih =>
      subst h h'
      simp only [Ty.Closed, Ty.ClosedIn] at ih ⊢
      exact fun hc => ⟨hc.1, ih hc.2⟩
  | shrLoan h h' _ ih =>
      subst h h'
      simp only [Ty.Closed, Ty.ClosedIn] at ih ⊢
      exact fun hc => ⟨hc.1, ih hc.2⟩
  | resLoan h h' _ _ _ ihp ihc ihf =>
      subst h h'
      simp only [Ty.Closed, Ty.ClosedIn] at ihp ihc ihf ⊢
      exact fun hc => ⟨hc.1, ihp hc.2.1, ihc hc.2.2.1, hc.2.2.2.1, ihf hc.2.2.2.2⟩
  | variants h h' _ hnone hlenυ _ ih =>
      subst h h'
      simp only [Ty.Closed, Ty.ClosedIn, Variants.LC_iff]
      exact fun hc => ⟨hc.1, Variants.forall_of_pointwise hnone hlenυ
        (fun n υs υs' hn k hk hk' hx => ih n υs υs' hn k hk hk' hx) hc.2⟩
  | @fnPtr τ τ' n C τs τs' τs'' τ₀ τ'₀ τ''₀ βs h h' hfresh hlen hlen' _ hclose _ hclose₀
      ihs ih =>
      subst h h' hclose₀
      have hβ : βs.length = n := hfresh.1
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff,
        List.forall_mem_iff_forall_getElem]
      rintro ⟨hC, hτs, hτ₀⟩
      have hclose' : ∀ X : Ty, X.Closed → (X.close βs).ClosedIn [n] := fun X hX => by
        have := Ty.closedIn_closeLft βs X [] hX
        rw [hβ] at this
        exact this
      refine ⟨hC, fun k hk => ?_, hclose' _ (ih (Ty.LC_openBody (by simpa using hβ) hτ₀))⟩
      rw [hclose k (by omega)]
      exact hclose' _ (ihs k (by omega) (Ty.LC_openBody (by simpa using hβ) (hτs k (by omega))))
  | ifThenElseTrue h hb _ ih =>
      subst h
      simp only [Ty.Closed, Ty.ClosedIn] at ih ⊢
      exact fun hc => ih hc.1
  | ifThenElseFalse h hb _ ih =>
      subst h
      simp only [Ty.Closed, Ty.ClosedIn] at ih ⊢
      exact fun hc => ih hc.2
  | ifThenElseOther h hs h' _ _ ih₀ ih₁ =>
      subst h h'
      simp only [Ty.Closed, Ty.ClosedIn] at ih₀ ih₁ ⊢
      exact fun hc => ⟨ih₀ hc.1, ih₁ hc.2⟩

/-- Replacing the fields of a well-formed constructor application by compatible ones
    gives a compatible type. -/
private theorem cons_fields_compat {D : DeclCtx} {Δ : TyVarCtx}
    {T : String} {n : Nat} {τs υs υs' : List Ty}
    (hw : (Ty.cons T n τs υs).WellFormedL D Δ)
    (hlen : υs'.length = υs.length)
    (hc : ∀ j (hj : j < υs'.length), Compat D υs'[j] (υs[j]'(by omega))) :
    Compat D (.cons T n τs υs') (.cons T n τs υs) := by
  obtain ⟨-, ⟨T_d, hd, hτ, hn, hf, hfields⟩, -⟩ := Ty.WellFormedL.cons_iff.mp hw
  have hold : Compat D (.cons T n τs υs)
      (.adt T ((List.replicate T_d.lifetimes.length (none : Option Lifetime)).map
        LftVar.ofOpt) τs) := by
    refine .consAdtOld rfl rfl hd (by simp) rfl (fun _ _ => .refl) hn rfl hf.symm ?_ hτ.symm
    intro j hj
    exact (hfields j (by omega) hj).symm
  have hnew : Compat D (.cons T n τs υs')
      (.adt T ((List.replicate T_d.lifetimes.length (none : Option Lifetime)).map
        LftVar.ofOpt) τs) := by
    refine .consAdtOld rfl rfl hd (by simp) rfl (fun _ _ => .refl)
      hn rfl (hlen.trans hf.symm) ?_ hτ.symm
    intro j hj
    exact .trans (hc j hj) (hfields j (by omega) (by omega)).symm
  exact .trans hnew hold.symm

/-- **An expansion only changes symbolic guards: it preserves layout.** -/
theorem Ty.Expand.compat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {s : SymbolicId} {b : Bool} {τ τ' : Ty} (h : Ty.Expand s b τ τ') :
    τ.WellFormedL D Δ → τ.Closed → Compat D τ' τ := by
  induction h with
  | lit h h' => subst h h'; exact fun _ _ => .refl
  | var h h' => subst h h'; exact fun _ _ => .refl
  | symbolic h h' => subst h h'; exact fun _ _ => .refl
  | bot h h' => subst h h'; exact fun _ _ => .refl
  | tuple h h' hlen _ ih =>
      subst h h'
      intro hw hc
      simp only [Ty.WellFormedL.tuple_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
      refine .tuple rfl rfl hlen.symm fun i hi => ?_
      exact ih i (by omega) (hw _ (List.getElem_mem _)) (hc _ (List.getElem_mem _))
  | adt h h' hlen _ ih =>
      subst h h'
      intro hw hc
      simp only [Ty.WellFormedL] at hw
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
      refine .adt rfl rfl rfl hlen.symm fun i hi => ?_
      exact ih i (by omega) (hw.2 _ (List.getElem_mem _)) (hc.2 _ (List.getElem_mem _))
  | cons h h' hlen _ ih =>
      subst h h'
      intro hw hc
      have hwf := Ty.WellFormedL.cons_iff.mp hw
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
      refine cons_fields_compat hw hlen.symm fun i hi => ?_
      exact ih i (by omega) (hwf.2.2 _ (List.getElem_mem _)) (hc.2 _ (List.getElem_mem _))
  | mutBorrow h h' _ _ ihp ihc =>
      subst h h'
      intro hw hc
      simp only [Ty.WellFormedL.mutBorrow_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact .mutBorrow rfl rfl (ihp hw.2.1 hc.2.1) (ihc hw.2.2 hc.2.2)
  | shrBorrow h h' _ ih =>
      subst h h'
      intro hw hc
      simp only [Ty.WellFormedL.shrBorrow_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact .shrBorrow rfl rfl (ih hw hc.2)
  | mutLoan h h' _ ih =>
      subst h h'
      intro hw hc
      simp only [Ty.WellFormedL.mutLoan_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact (Compat.mutLoan rfl (ih hw hc.2)).trans (Compat.mutLoan rfl (.refl)).symm
  | shrLoan h h' _ ih =>
      subst h h'
      intro hw hc
      simp only [Ty.WellFormedL.shrLoan_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact (Compat.shrLoan rfl (ih hw hc.2)).trans (Compat.shrLoan rfl (.refl)).symm
  | box h h' _ ih =>
      subst h h'
      intro hw hc
      simp only [Ty.WellFormedL.box_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact .box rfl rfl (ih hw hc)
  | resBorrow h h' _ _ ihp ihf =>
      subst h h'
      intro hw hc
      simp only [Ty.WellFormedL.resBorrow_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact (Compat.resBorrow rfl (.mutBorrow rfl rfl (ihf hw.2.2 hc.2.2.2)
        (ihp hw.2.1 hc.2.1))).trans (Compat.resBorrow rfl (.refl)).symm
  | resLoan h h' _ _ _ ihp ihc ihf =>
      subst h h'
      intro hw hc
      simp only [Ty.WellFormedL.resLoan_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      have hp := ihp hw.2.2.1 hc.2.1
      have hc' := ihc hw.2.2.2.1 hc.2.2.1
      have hf := ihf hw.2.2.2.2 hc.2.2.2.2
      exact (Compat.resLoan rfl
        (hp.trans (hw.1.trans hc'.symm))
        (hc'.trans (hw.1.symm.trans (hw.2.1.trans hf.symm))) hc').trans
        (Compat.resLoan rfl hw.1 (hw.1.symm.trans hw.2.1) (.refl)).symm
  | @fnPtr τ τ' n C τs τs' τs'' τ₀ τ'₀ τ''₀ βs h h' hfresh hlen hlen' hexs hclose hex₀
      hclose₀ ihs ih =>
      subst h h' hclose₀
      intro hw hc
      have hβ : βs.length = n := hfresh.1
      obtain ⟨hC, hτs, hτ⟩ := (Ty.WellFormedL.fnPtr_iff_at hD βs hβ hc).mp hw
      have hc' := hc
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc'
      have hop : ∀ X : Ty, X.ClosedIn [n] → (X.open (βs.map some)).Closed :=
        fun X hX => Ty.LC_openBody (by simpa using hβ) hX
      refine .fnPtr rfl rfl hβ hβ hlen.symm hC hC (fun k hk => ?_) ?_
      · have hk' : k < τs.length := by omega
        have hok := hop _ (hc'.2.1 _ (List.getElem_mem hk'))
        rw [hclose k hk', Ty.openBody_closeBody βs ((hexs k hk').closed hok)]
        exact ihs k hk' (hτs _ (List.getElem_mem hk')) hok
      · have hok := hop _ hc'.2.2
        rw [Ty.openBody_closeBody βs (hex₀.closed hok)]
        exact ih hτ hok
  | ifThenElseTrue h hb _ ih =>
      subst h hb
      intro hw hc
      simp only [Ty.WellFormedL.ifThenElse_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact (ih hw.2.1 hc.1).trans (Compat.ifThenElse rfl (.refl) hw.1.symm).symm
  | ifThenElseFalse h hb _ ih =>
      subst h hb
      intro hw hc
      simp only [Ty.WellFormedL.ifThenElse_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact (ih hw.2.2 hc.2).trans (Compat.ifThenElse rfl hw.1 (.refl)).symm
  | ifThenElseOther h hs h' _ _ ih₀ ih₁ =>
      subst h h'
      intro hw hc
      simp only [Ty.WellFormedL.ifThenElse_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      have hl := ih₀ hw.2.1 hc.1
      have hr := ih₁ hw.2.2 hc.2
      exact .ifThenElse rfl
        (hl.trans (Compat.ifThenElse rfl (.refl) hw.1.symm).symm)
        (hr.trans (Compat.ifThenElse rfl hw.1 (.refl)).symm)
  | @variants _ _ _ _ V V' h h' hV hnone hlenυ _ ih =>
      subst h h'
      intro hw hc
      have hwV := (Ty.WellFormedL.variants_iff.mp hw).2.2
      simp only [Ty.Closed, Ty.ClosedIn, Variants.LC_iff] at hc
      by_cases hne : ∃ n, Variants.lookup V' n ≠ none
      case neg =>
        obtain rfl := Variants.eq_of_empty hV.symm (fun n => (hnone n).symm) hne
        exact .refl
      refine Compat.variants_of_fields hw hV.symm (fun n υs' h' => ?_) hne
      cases hn : Variants.lookup _ n with
      | none => rw [(hnone n).mp hn] at h'; cases h'
      | some υs =>
          have hl := hlenυ n υs υs' ⟨hn, h'⟩
          have hm := Variants.lookup_mem hn
          exact ⟨υs, rfl, hl.symm, fun k hk hk' => ih n υs υs' ⟨hn, h'⟩ k hk' hk
            (hwV υs hm _ (List.getElem_mem hk')) (hc.2 υs hm _ (List.getElem_mem hk'))⟩

/-- **An expansion of a well-formed type is well formed.** -/
theorem Ty.Expand.wellFormed {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {s : SymbolicId} {b : Bool} {τ τ' : Ty} (h : Ty.Expand s b τ τ')
    (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ := by
  have hc := hw.closed _
  have hc' := h.closed hc
  exact Ty.WellFormed.iff_closed_L.mpr
    ⟨hc', ((h.compat hD hw.toL hc).wellFormedL_iff hD hc').mpr hw.toL⟩

/-- The structural expansion of a well-formed type is well formed. -/
private theorem wellFormed_expandFn {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (s : SymbolicId) (b : Bool) {τ : Ty} (hw : τ.WellFormed D Δ) :
    (τ.expandFn s b).WellFormed D Δ := by
  have hc : (τ.expandFn s b).Closed := Ty.ClosedIn.expandFn s b (hw.closed _)
  exact Ty.WellFormed.iff_closed_L.mpr
    ⟨hc, ((Ty.compat_expand s b τ hw).wellFormedL_iff hD hc).mpr hw.toL⟩

/-- **The structural expansion of a well-formed type is a subtype of any of its
    expansions**: they only differ in their layout annotations. -/
theorem Ty.Expand.subtype_expandFn {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (Γ : LftCtx) (Α : LftSet) {s : SymbolicId} {b : Bool} {τ τ' : Ty}
    (h : Ty.Expand s b τ τ') (hw : τ.WellFormed D Δ) :
    Subtype D Δ Γ Α (τ.expandFn s b) τ' := by
  have hw' := h.wellFormed hD hw
  have hwe := wellFormed_expandFn hD s b hw
  have he := h.erase_eq
  exact ((Ty.LayoutEquivalent.of_erase hD hwe.toLayout hw'.toLayout he.1.symm
    he.2.symm).subtype hD Δ Γ Α hwe hw').1

/-- **The structural expansion of a well-formed type is layout equivalent to any of its
    expansions.** -/
theorem Ty.Expand.layoutEquivalent_expandFn {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {s : SymbolicId} {b : Bool} {τ τ' : Ty}
    (h : Ty.Expand s b τ τ') (hw : τ.WellFormed D Δ) :
    Ty.LayoutEquivalent D (τ.expandFn s b) τ' := by
  have he := h.erase_eq
  exact Ty.LayoutEquivalent.of_erase hD (wellFormed_expandFn hD s b hw).toLayout
    (h.wellFormed hD hw).toLayout he.1.symm he.2.symm

/-- **An expansion of an environment with well-formed bindings has well-formed
    bindings.** -/
theorem Env.Expand.wellFormedV {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {s : SymbolicId} {b : Bool} {Ω Ω' : Env}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) (h : Env.Expand s b Ω Ω') :
    ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ := by
  obtain ⟨bs⟩ := Ω
  obtain ⟨bs'⟩ := Ω'
  simp only [Env.Expand] at h
  simp only at hw ⊢
  induction h with
  | nil => exact fun _ hp => by simp at hp
  | @cons p p' l l' hp _ ih =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (hp.2.wellFormed hD (hw p (List.mem_cons_self ..)).toWF).toV
      · exact ih (fun q hq => hw q (List.mem_cons_of_mem _ hq)) q hq

/-- **The structural expansion of an environment with well-formed bindings is layout
    equivalent to any of its expansions.** -/
theorem Env.Expand.layoutEquivalent_expandFn {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {s : SymbolicId} {b : Bool} {Ω Ω' : Env}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) (h : Env.Expand s b Ω Ω') :
    Env.LayoutEquivalent D (Ω.expandFn s b) Ω' := by
  obtain ⟨bs⟩ := Ω
  obtain ⟨bs'⟩ := Ω'
  simp only [Env.Expand] at h
  simp only [Env.LayoutEquivalent, Env.expandFn] at hw ⊢
  induction h with
  | nil => exact .nil
  | @cons p p' l l' hp _ ih =>
      exact .cons ⟨hp.1, hp.2.layoutEquivalent_expandFn hD (hw p (List.mem_cons_self ..)).toWF⟩
        (ih fun q hq => hw q (List.mem_cons_of_mem _ hq))

/-- **An expansion keeps the lifetimes valid**: the lifetimes ignore the layout
    annotations. -/
theorem Ty.Expand.allValid {Γ : LftCtx} {s : SymbolicId} {b : Bool} {τ τ' : Ty}
    (h : Ty.Expand s b τ τ') (hv : τ.ValidLifetimes Γ) : τ'.ValidLifetimes Γ := by
  rw [← Ty.allValid_eraseLayout_iff, h.erase_eq.1, Ty.allValid_eraseLayout_iff]
  exact Ty.ValidLifetimes.expandFn s b τ hv

/-- **`Reorg-Subtype` reorganizes the structural expansion of an environment into any
    of its expansions**, when its bindings are well formed and its lifetimes valid. -/
theorem Env.Expand.reorg_expandFn {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {s : SymbolicId} {b : Bool} {Ω Ω' : Env}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) (hv : Env.ValidLifetimes Γ Ω)
    (h : Env.Expand s b Ω Ω') : Reorg D Δ Γ (Ω.expandFn s b) Γ Ω' := by
  obtain ⟨bs⟩ := Ω
  obtain ⟨bs'⟩ := Ω'
  simp only [Env.Expand] at h
  have hsub : Env.Subtype D Δ Γ (Env.expandFn s b ⟨bs⟩) ⟨bs'⟩ ∧
      Env.ValidLifetimes Γ ⟨bs'⟩ := by
    rw [Env.Subtype.iff_forall₂]
    simp only [Env.ValidLifetimes, Env.expandFn] at hw hv ⊢
    induction h with
    | nil => exact ⟨.nil, fun _ _ hp => by simp at hp⟩
    | @cons p p' l l' hp _ ih =>
        obtain ⟨ihs, ihv⟩ := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
          (fun x τ hq => hv x τ (List.mem_cons_of_mem _ hq))
        refine ⟨.cons ⟨hp.1, hp.2.subtype_expandFn hD Γ ∅ (hw p (List.mem_cons_self ..))⟩ ihs,
          fun x τ hq => ?_⟩
        rcases List.mem_cons.mp hq with heq | hq
        · subst heq
          exact hp.2.allValid (hv p.1 p.2 (List.mem_cons_self ..))
        · exact ihv x τ hq
  exact (DirectReorg.subtype rfl hsub.1 hsub.2).toReorg

/-- A block evaluation may start with any further reorganization. -/
theorem EvalBlock.reorg_prepend {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₁ : LftCtx}
    {Ω Ω₁ : Env} {b : Block} {Out : Set Outcome} (hr : Reorg D Δ Γ Ω Γ₁ Ω₁)
    (h : EvalBlock D Δ Γ₁ Ω₁ b Out) : EvalBlock D Δ Γ Ω b Out := by
  cases h with
  | empty hb hr' hOut => exact .empty hb (.trans hr hr') hOut
  | seq hb hr' hs ht hexit hOut =>
      exact .seq hb (.trans hr hr') hs ht hexit hOut

end BorrowCheck.BC

end
