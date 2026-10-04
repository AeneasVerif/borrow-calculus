/-
  BorrowCheck.LLBCA.Proofs.SymbolFacts — proof-only facts about symbol facts
  and type-guard resolution.
-/
module

public import BorrowCheck.LLBCA.SymbolFacts
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.Proofs.StrongEnd.Transport

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- A known guard is a recorded boolean fact. -/
theorem SymbolFacts.lookup_of_guard {S : SymbolFacts} {s : BC.SymbolId} {b : Bool}
    (h : S.guard s = some b) : S.lookup s = some (.bool b) := by
  unfold SymbolFacts.guard at h
  split at h
  · rename_i b' hl
    cases h
    exact hl
  · cases h

/-- Resolved shared comparisons survive lifetime-context weakening. -/
theorem ResolvedSharedSubtype.mono {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : LftCtx}
    {S : SymbolFacts} {τ τ' : BC.Value} (hΓΓ' : BC.Ctx.Le Γ Γ')
    (h : ResolvedSharedSubtype D Δ Γ S τ τ') : ResolvedSharedSubtype D Δ Γ' S τ τ' :=
  BC.SharedSubtype.mono hΓΓ' h

/-- Resolved shared comparisons survive killing a lifetime. -/
theorem ResolvedSharedSubtype.kill_mono {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {S : SymbolFacts} {τ τ' : BC.Value} (α : Option BC.Lifetime)
    (h : ResolvedSharedSubtype D Δ Γ S τ τ') :
    ResolvedSharedSubtype D Δ (Γ.kill α) S τ τ' :=
  BC.SharedSubtype.kill_mono α h

/-! ### Resolution preserves layouts (K1) -/

/-- A well-formed type is compatible with its resolution: resolving a known
    conditional selects an alternative of the same layout. -/
theorem SymbolFacts.compat_resolve {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (S : SymbolFacts)
    {τ : BC.Value} (hw : τ.WellFormed D Δ) : BC.Compat D τ (S.resolve τ) := by
  revert hw
  apply BC.Value.rec
    (motive_1 := fun τ => τ.WellFormed D Δ → BC.Compat D τ (S.resolve τ))
    (motive_2 := fun vs => ∀ v ∈ vs, v.WellFormed D Δ → BC.Compat D v (S.resolve v))
    (t := τ)
  case lit =>
    intro l _
    simp only [SymbolFacts.resolve]
    exact .refl rfl
  case var =>
    intro a _
    simp only [SymbolFacts.resolve]
    exact .refl rfl
  case tuple =>
    intro vs ih hw
    simp only [BC.Value.WellFormed] at hw
    simp only [SymbolFacts.resolve]
    refine .tuple rfl rfl (by simp) ?_
    intro i hi
    simpa only [List.getElem_map] using
      ih vs[i] (List.getElem_mem hi) (hw _ (List.getElem_mem hi))
  case mutBorrow =>
    intro α p c ihp ihc hw
    simp only [BC.Value.WellFormed] at hw
    simp only [SymbolFacts.resolve]
    exact .mutBorrow rfl rfl (ihp hw.2.1) (ihc hw.2.2)
  case shrBorrow =>
    intro α v ih hw
    simp only [BC.Value.WellFormed] at hw
    simp only [SymbolFacts.resolve]
    exact .shrBorrow rfl rfl (ih hw)
  case mutLoan =>
    intro α v ih hw
    simp only [BC.Value.WellFormed] at hw
    simp only [SymbolFacts.resolve]
    exact .mutLoan rfl (BC.Compat.mutLoan rfl (ih hw).symm).symm
  case shrLoan =>
    intro α v ih hw
    simp only [BC.Value.WellFormed] at hw
    simp only [SymbolFacts.resolve]
    exact .shrLoan rfl (BC.Compat.shrLoan rfl (ih hw).symm).symm
  case resBorrow =>
    intro α p β f ihp ihf hw
    simp only [BC.Value.WellFormed] at hw
    simp only [SymbolFacts.resolve]
    exact .resBorrow rfl (BC.Compat.resBorrow rfl
      (BC.Compat.mutBorrow rfl rfl (ihf hw.2.2).symm (ihp hw.2.1).symm)).symm
  case resLoan =>
    intro α p c β f ihp ihc ihf hw
    simp only [BC.Value.WellFormed] at hw
    obtain ⟨hpc, hpf, hwp, hwc, hwf⟩ := hw
    have hcf : BC.Compat D c f := hpc.symm.trans hpf
    simp only [SymbolFacts.resolve]
    exact .resLoan rfl hpc hcf (BC.Compat.resLoan rfl
      ((ihp hwp).symm.trans (hpc.trans (ihc hwc)))
      ((ihc hwc).symm.trans (hcf.trans (ihf hwf))) (ihc hwc).symm).symm
  case box =>
    intro v ih hw
    simp only [BC.Value.WellFormed] at hw
    simp only [SymbolFacts.resolve]
    exact .box rfl rfl (ih hw)
  case adt =>
    intro T αs vs ih hw
    obtain ⟨_, hargs⟩ := BC.Value.WellFormed.adt_iff.mp hw
    simp only [SymbolFacts.resolve]
    refine .adt rfl rfl rfl (by simp) ?_
    intro i hi
    simpa only [List.getElem_map] using
      ih vs[i] (List.getElem_mem hi) (hargs _ (List.getElem_mem hi))
  case cons =>
    intro T n τs υs _ ihυ hw
    obtain ⟨_, ⟨T_d, hd, _, hn, hflen, hfc⟩, hυs⟩ := BC.Value.WellFormed.cons_iff.mp hw
    simp only [SymbolFacts.resolve]
    have h₁ : BC.Compat D (.cons T n τs υs)
        (.adt T (List.replicate T_d.lifetimes.length none) τs) :=
      .consAdt rfl rfl hd (by simp) rfl (fun j _ => .refl rfl) hn rfl hflen.symm
        (fun k hk => (hfc k (by omega) hk).symm)
    have h₂ : BC.Compat D (.cons T n τs (υs.map (SymbolFacts.resolve S)))
        (.adt T (List.replicate T_d.lifetimes.length none) τs) := by
      refine .consAdt rfl rfl hd (by simp) rfl (fun j _ => .refl rfl) hn rfl
        (by simpa using hflen.symm) ?_
      intro k hk
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact (ihυ υs[k] (List.getElem_mem hk) (hυs _ (List.getElem_mem hk))).symm.trans
        (hfc k (by omega) hk).symm
    exact h₁.trans h₂.symm
  case bot =>
    intro v _ _
    simp only [SymbolFacts.resolve]
    exact .refl rfl
  case symbolic =>
    intro s l _
    simp only [SymbolFacts.resolve]
    exact .refl rfl
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ hw
    obtain ⟨hc, hw₀, hw₁⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hw
    cases hg : S.guard s with
    | none =>
        simp only [SymbolFacts.resolve, hg]
        have h₀ : BC.Compat D (.ifThenElse s (S.resolve τ₀) (S.resolve τ₁)) τ₀ :=
          .ifThenElse rfl (ih₀ hw₀).symm ((ih₁ hw₁).symm.trans hc.symm)
        exact .ifThenElse rfl h₀.symm (hc.symm.trans h₀.symm)
    | some b =>
        cases b with
        | true =>
            simp only [SymbolFacts.resolve, hg]
            exact .ifThenElse rfl (ih₀ hw₀) (hc.symm.trans (ih₀ hw₀))
        | false =>
            simp only [SymbolFacts.resolve, hg]
            exact .ifThenElse rfl (hc.trans (ih₁ hw₁)) (ih₁ hw₁)
  case nil =>
    intro v hv
    simp at hv
  case cons =>
    intro v vs ih iht w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih
    · exact iht w hw

/-- Resolution preserves well-formedness. -/
theorem SymbolFacts.wellFormed_resolve {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} (S : SymbolFacts) {τ : BC.Value} (hw : τ.WellFormed D Δ) :
    (S.resolve τ).WellFormed D Δ :=
  (BC.Compat.wellFormed_iff hD (S.compat_resolve hw)).mp hw

/-- Resolution only selects conditional alternatives, so it keeps every
    lifetime valid. -/
theorem SymbolFacts.allValidLifetimes_resolve (S : SymbolFacts) {Γ : LftCtx}
    {τ : BC.Value} (h : τ.AllValidLifetimes Γ) : (S.resolve τ).AllValidLifetimes Γ := by
  revert h
  apply BC.Value.rec
    (motive_1 := fun τ => τ.AllValidLifetimes Γ → (S.resolve τ).AllValidLifetimes Γ)
    (motive_2 := fun vs => BC.Values.AllValidLifetimes Γ vs →
      BC.Values.AllValidLifetimes Γ (vs.map (SymbolFacts.resolve S)))
    (t := τ)
  case lit =>
    intro l h
    simpa only [SymbolFacts.resolve] using h
  case var =>
    intro a h
    simpa only [SymbolFacts.resolve] using h
  case tuple =>
    intro vs ih h
    simp only [BC.Value.AllValidLifetimes] at h
    simp only [SymbolFacts.resolve, BC.Value.AllValidLifetimes]
    exact ih h
  case mutBorrow =>
    intro α p c ihp ihc h
    simp only [BC.Value.AllValidLifetimes] at h
    simp only [SymbolFacts.resolve, BC.Value.AllValidLifetimes]
    exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow =>
    intro α v ih h
    simp only [BC.Value.AllValidLifetimes] at h
    simp only [SymbolFacts.resolve, BC.Value.AllValidLifetimes]
    exact ⟨h.1, ih h.2⟩
  case mutLoan =>
    intro α v ih h
    simp only [BC.Value.AllValidLifetimes] at h
    simp only [SymbolFacts.resolve, BC.Value.AllValidLifetimes]
    exact ⟨h.1, ih h.2⟩
  case shrLoan =>
    intro α v ih h
    simp only [BC.Value.AllValidLifetimes] at h
    simp only [SymbolFacts.resolve, BC.Value.AllValidLifetimes]
    exact ⟨h.1, ih h.2⟩
  case resBorrow =>
    intro α p β f ihp ihf h
    simp only [BC.Value.AllValidLifetimes] at h
    simp only [SymbolFacts.resolve, BC.Value.AllValidLifetimes]
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf h
    simp only [BC.Value.AllValidLifetimes] at h
    simp only [SymbolFacts.resolve, BC.Value.AllValidLifetimes]
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  case box =>
    intro v ih h
    simp only [BC.Value.AllValidLifetimes] at h
    simp only [SymbolFacts.resolve, BC.Value.AllValidLifetimes]
    exact ih h
  case adt =>
    intro T αs vs ih h
    simp only [BC.Value.AllValidLifetimes] at h
    simp only [SymbolFacts.resolve, BC.Value.AllValidLifetimes]
    exact ⟨h.1, ih h.2⟩
  case cons =>
    intro T n τs υs _ ihυ h
    simp only [BC.Value.AllValidLifetimes] at h
    simp only [SymbolFacts.resolve, BC.Value.AllValidLifetimes]
    exact ihυ h
  case bot =>
    intro v _ h
    simpa only [SymbolFacts.resolve] using h
  case symbolic =>
    intro s l h
    simpa only [SymbolFacts.resolve] using h
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ h
    simp only [BC.Value.AllValidLifetimes] at h
    cases hg : S.guard s with
    | none =>
        simp only [SymbolFacts.resolve, hg, BC.Value.AllValidLifetimes]
        exact ⟨ih₀ h.1, ih₁ h.2⟩
    | some b =>
        cases b with
        | true =>
            simp only [SymbolFacts.resolve, hg]
            exact ih₀ h.1
        | false =>
            simp only [SymbolFacts.resolve, hg]
            exact ih₁ h.2
  case nil =>
    intro h
    simpa only [List.map_nil] using h
  case cons =>
    intro v vs ih iht h
    simp only [BC.Values.AllValidLifetimes] at h
    simp only [List.map_cons, BC.Values.AllValidLifetimes]
    exact ⟨ih h.1, iht h.2⟩

/-- Resolution only selects conditional alternatives, so it introduces no
    lifetime. -/
theorem SymbolFacts.lifetimes_resolve_subset (S : SymbolFacts) (τ : BC.Value) :
    (S.resolve τ).lifetimes ⊆ τ.lifetimes := by
  apply BC.Value.rec
    (motive_1 := fun τ => (S.resolve τ).lifetimes ⊆ τ.lifetimes)
    (motive_2 := fun vs => ∀ v ∈ vs, (S.resolve v).lifetimes ⊆ v.lifetimes)
    (t := τ)
  case lit =>
    intro l
    simp only [SymbolFacts.resolve, subset_refl]
  case var =>
    intro a
    simp only [SymbolFacts.resolve, subset_refl]
  case tuple =>
    intro vs ih x hx
    simp only [SymbolFacts.resolve, BC.Value.lifetimes, mem_foldl_union,
      Finset.notMem_empty, false_or, List.mem_map] at hx ⊢
    obtain ⟨_, ⟨v, hv, rfl⟩, hxv⟩ := hx
    exact ⟨v, hv, ih v hv hxv⟩
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [SymbolFacts.resolve, BC.Value.lifetimes]
    exact Finset.union_subset_union (Finset.union_subset_union subset_rfl ihp) ihc
  case shrBorrow =>
    intro α v ih
    simp only [SymbolFacts.resolve, BC.Value.lifetimes]
    exact Finset.union_subset_union subset_rfl ih
  case mutLoan =>
    intro α v ih
    simp only [SymbolFacts.resolve, BC.Value.lifetimes]
    exact Finset.union_subset_union subset_rfl ih
  case shrLoan =>
    intro α v ih
    simp only [SymbolFacts.resolve, BC.Value.lifetimes]
    exact Finset.union_subset_union subset_rfl ih
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [SymbolFacts.resolve, BC.Value.lifetimes]
    exact Finset.union_subset_union
      (Finset.union_subset_union (Finset.union_subset_union subset_rfl ihp) subset_rfl) ihf
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [SymbolFacts.resolve, BC.Value.lifetimes]
    exact Finset.union_subset_union (Finset.union_subset_union
      (Finset.union_subset_union (Finset.union_subset_union subset_rfl ihp) ihc)
      subset_rfl) ihf
  case box =>
    intro v ih
    simpa only [SymbolFacts.resolve, BC.Value.lifetimes] using ih
  case adt =>
    intro T αs vs ih
    simp only [SymbolFacts.resolve, BC.Value.lifetimes]
    refine Finset.union_subset_union subset_rfl ?_
    intro x hx
    simp only [mem_foldl_union, Finset.notMem_empty, false_or, List.mem_map] at hx ⊢
    obtain ⟨_, ⟨v, hv, rfl⟩, hxv⟩ := hx
    exact ⟨v, hv, ih v hv hxv⟩
  case cons =>
    intro T n τs υs _ ihυ x hx
    simp only [SymbolFacts.resolve, BC.Value.lifetimes, mem_foldl_union,
      Finset.notMem_empty, false_or, List.mem_map] at hx ⊢
    obtain ⟨_, ⟨v, hv, rfl⟩, hxv⟩ := hx
    exact ⟨v, hv, ihυ v hv hxv⟩
  case bot =>
    intro v _
    simp only [SymbolFacts.resolve, subset_refl]
  case symbolic =>
    intro s l
    simp only [SymbolFacts.resolve, subset_refl]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    cases hg : S.guard s with
    | none =>
        simp only [SymbolFacts.resolve, hg, BC.Value.lifetimes]
        exact Finset.union_subset_union ih₀ ih₁
    | some b =>
        cases b with
        | true =>
            simp only [SymbolFacts.resolve, hg, BC.Value.lifetimes]
            exact ih₀.trans Finset.subset_union_left
        | false =>
            simp only [SymbolFacts.resolve, hg, BC.Value.lifetimes]
            exact ih₁.trans Finset.subset_union_right
  case nil =>
    intro v hv
    simp at hv
  case cons =>
    intro v vs ih iht w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih
    · exact iht w hw

/-- Resolution preserves compatibility of well-formed types. -/
theorem SymbolFacts.compat_resolve_both {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (S : SymbolFacts) {τ τ' : BC.Value} (hw : τ.WellFormed D Δ)
    (hw' : τ'.WellFormed D Δ) (hc : BC.Compat D τ τ') :
    BC.Compat D (S.resolve τ) (S.resolve τ') :=
  (S.compat_resolve hw).symm.trans (hc.trans (S.compat_resolve hw'))

/-! ### Resolution and declaration instantiation -/

private theorem symbols_empty_of_mem' {vs : List BC.Value}
    (hs : vs.foldl (fun acc v => acc ∪ v.symbols) ∅ = ∅)
    {v : BC.Value} (hv : v ∈ vs) : v.symbols = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hmem
  have h : s ∈ vs.foldl (fun acc v => acc ∪ v.symbols) ∅ := by
    rw [mem_foldl_union]
    exact Or.inr ⟨v, hv, hmem⟩
  simp only [hs, Finset.notMem_empty] at h

private theorem tyArg_resolve (S : SymbolFacts) (T_d : BC.TypeDecl) (τs : List BC.Value)
    (a : String) :
    S.resolve ((T_d.tyArg τs a).getD (.var a)) =
      (T_d.tyArg (τs.map S.resolve) a).getD (.var a) := by
  unfold BC.TypeDecl.tyArg
  cases T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [SymbolFacts.resolve]
  | some i =>
      simp only [List.getElem?_map]
      cases τs[i]? with
      | none => simp [SymbolFacts.resolve]
      | some v => rfl

/-- Resolution commutes with declaration instantiation up to compatible layout
    annotations: layout positions keep the unresolved arguments. -/
theorem SymbolFacts.substDecl_resolve_layoutEquivalent (S : SymbolFacts)
    {D : BC.DeclCtx} {T_d : BC.TypeDecl} {Δ : BC.TyVarCtx}
    {αs : List (Option BC.Lifetime)} {τs : List BC.Value}
    (hok : BC.SubstWfOk D T_d Δ τs (τs.map S.resolve))
    {τ : BC.Value} (hw : τ.WellFormed D T_d.boundTyVarCtx)
    (hs : τ.symbols = ∅) :
    BC.Value.LayoutEquivalent D (S.resolve (τ.substDecl T_d αs τs))
      (τ.substDecl T_d αs (τs.map S.resolve)) := by
  revert hw hs
  apply BC.Value.rec
    (motive_1 := fun τ => τ.WellFormed D T_d.boundTyVarCtx →
      τ.symbols = ∅ →
      BC.Value.LayoutEquivalent D (S.resolve (τ.substDecl T_d αs τs))
        (τ.substDecl T_d αs (τs.map S.resolve)))
    (motive_2 := fun vs => ∀ v ∈ vs,
      v.WellFormed D T_d.boundTyVarCtx → v.symbols = ∅ →
      BC.Value.LayoutEquivalent D (S.resolve (v.substDecl T_d αs τs))
        (v.substDecl T_d αs (τs.map S.resolve)))
    (t := τ)
  case lit =>
    intro l _ _
    simp only [BC.Value.substDecl, SymbolFacts.resolve]
    exact .refl rfl
  case var =>
    intro a _ _
    simp only [BC.Value.substDecl, tyArg_resolve]
    exact .refl rfl
  case symbolic =>
    intro s l _ hs
    simp [BC.Value.symbols] at hs
  case tuple =>
    intro vs ih hw hs
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.symbols] at hs
    simp only [BC.Value.substDecl, SymbolFacts.resolve, List.map_map]
    refine .tuple rfl rfl (by simp) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map, Function.comp] using
      ih vs[i] (List.getElem_mem hi) (hw _ (List.getElem_mem hi))
        (symbols_empty_of_mem' hs (List.getElem_mem hi))
  case mutBorrow =>
    intro α p c ihp ihc hw hs
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.symbols, Finset.union_eq_empty] at hs
    simp only [BC.Value.substDecl, SymbolFacts.resolve]
    exact .mutBorrow rfl rfl (ihp hw.2.1 hs.1) (ihc hw.2.2 hs.2)
  case shrBorrow =>
    intro α v ih hw hs
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.symbols] at hs
    simp only [BC.Value.substDecl, SymbolFacts.resolve]
    exact .shrBorrow rfl rfl (ih hw hs)
  case mutLoan =>
    intro α v ih hw hs
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.symbols] at hs
    simp only [BC.Value.substDecl, SymbolFacts.resolve]
    exact .mutLoan rfl rfl (ih hw hs)
  case shrLoan =>
    intro α v ih hw hs
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.symbols] at hs
    simp only [BC.Value.substDecl, SymbolFacts.resolve]
    exact .shrLoan rfl rfl (ih hw hs)
  case resBorrow =>
    intro α p β f ihp ihf hw hs
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.symbols, Finset.union_eq_empty] at hs
    simp only [BC.Value.substDecl, SymbolFacts.resolve]
    exact .resBorrow rfl rfl (ihp hw.2.1 hs.1) (ihf hw.2.2 hs.2)
  case resLoan =>
    intro α p c β f ihp ihc ihf hw hs
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.symbols, Finset.union_eq_empty] at hs
    simp only [BC.Value.substDecl, SymbolFacts.resolve]
    exact .resLoan rfl rfl (ihp hw.2.2.1 hs.1.1) (ihc hw.2.2.2.1 hs.1.2)
      (ihf hw.2.2.2.2 hs.2)
  case box =>
    intro v ih hw hs
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.symbols] at hs
    simp only [BC.Value.substDecl, SymbolFacts.resolve]
    exact .box rfl rfl (ih hw hs)
  case adt =>
    intro T βs vs ih hw hs
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.symbols] at hs
    obtain ⟨⟨U_d, hd, _, _⟩, hw⟩ := hw
    simp only [BC.Value.substDecl, SymbolFacts.resolve, List.map_map]
    refine .adt rfl rfl hd (by simp) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map, Function.comp] using
      ih vs[i] (List.getElem_mem hi) (hw _ (List.getElem_mem hi))
        (symbols_empty_of_mem' hs (List.getElem_mem hi))
  case cons =>
    intro T n vs ws _ ihw hw hs
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.symbols] at hs
    simp only [BC.Value.substDecl, SymbolFacts.resolve, List.map_map]
    refine .cons rfl rfl (by simp) ?_ (by simp) ?_
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      have hwi := hw.1 _ (List.getElem_mem hi)
      exact BC.Value.compat_substDecl hok hwi hwi.arityOk
    · intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map, Function.comp] using
        ihw ws[i] (List.getElem_mem hi) (hw.2.2 _ (List.getElem_mem hi))
          (symbols_empty_of_mem' hs (List.getElem_mem hi))
  case bot =>
    intro v _ hw _
    simp only [BC.Value.WellFormed] at hw
    simp only [BC.Value.substDecl, SymbolFacts.resolve]
    exact .bot rfl rfl (BC.Value.compat_substDecl hok hw hw.arityOk)
  case ifThenElse =>
    intro s v w _ _ _ hs
    simp [BC.Value.symbols] at hs
  case nil =>
    intro v hv
    simp at hv
  case cons =>
    intro v vs ih iht w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih
    · exact iht w hw

theorem SymbolFacts.fieldTypes_resolve_layoutEquivalent (S : SymbolFacts)
    {D : BC.DeclCtx} {T : String} {T_d : BC.TypeDecl} {Δ : BC.TyVarCtx}
    {αs : List (Option BC.Lifetime)} {τs : List BC.Value} {n : Nat}
    (hok : BC.SubstWfOk D T_d Δ τs (τs.map S.resolve))
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length) :
    BC.Value.LayoutEquivalent D (S.resolve (T_d.fieldTypes n αs τs)[k])
      ((T_d.fieldTypes n αs (τs.map S.resolve))[k]'(by
        simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [BC.TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
  obtain ⟨hconsistent, hctors, _, _, _⟩ := hok.decls.1 T T_d hd
  have hw := hctors _ hctor k hk'
  obtain ⟨_, _, _, _, _, _, _, hs⟩ := hconsistent
  have hs' := hs _ hctor _ (List.getElem_mem hk')
  simpa only [BC.TypeDecl.fieldTypes, List.getElem_map] using
    S.substDecl_resolve_layoutEquivalent hok hw hs'

private theorem resolve_substWfOk {D : BC.DeclCtx} (hD : D.WellFormed) (S : SymbolFacts)
    {Δ : BC.TyVarCtx} {T_d : BC.TypeDecl}
    {τs : List BC.Value} (hlen : T_d.typeVars.length = τs.length)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    BC.SubstWfOk D T_d Δ τs (τs.map S.resolve) := by
  refine ⟨hD, hlen, by simpa using hlen, hw, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
    exact S.wellFormed_resolve hD (hw v hv)
  · rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact (S.compat_resolve (hw v hv)).toShape

/-- Resolving an instantiated field type and instantiating with resolved
    arguments give mutually subtyped field types. -/
theorem SymbolFacts.fieldTypes_resolve_subtypes {D : BC.DeclCtx} (hD : D.WellFormed) (S : SymbolFacts)
    {Δ : BC.TyVarCtx} {T : String}
    {T_d : BC.TypeDecl} {αs : List (Option BC.Lifetime)} {τs : List BC.Value}
    (hd : D.HasTypeDecl T T_d) (hw : (BC.Value.adt T αs τs).WellFormed D Δ)
    {n : Nat} (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (Γ : LftCtx) (Α : BC.LftSet) :
    let v := S.resolve (T_d.fieldTypes n αs τs)[k]
    let w := (T_d.fieldTypes n αs (τs.map S.resolve))[k]'(by
      simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk)
    BC.Subtype D Δ Γ Α v w ∧ BC.Subtype D Δ Γ Α w v := by
  obtain ⟨⟨U_d, hu, hlenα, hlenτ⟩, hargs⟩ := BC.Value.WellFormed.adt_iff.mp hw
  have heq := hd.unique hu
  subst U_d
  have hok := resolve_substWfOk hD S hlenτ hargs
  have hfield := BC.TypeDecl.fieldTypes_wellFormed hD hd hw k hk
  have hw' : (BC.Value.adt T αs (τs.map S.resolve)).WellFormed D Δ :=
    BC.Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, hlenα, hok.len'⟩, hok.args'⟩
  have hfield' := BC.TypeDecl.fieldTypes_wellFormed hD hd hw' k
    (by simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk)
  exact (S.fieldTypes_resolve_layoutEquivalent hok hd hn k hk).subtype
    hD Δ Γ Α (S.wellFormed_resolve hD hfield) hfield'

/-! ### Resolution preserves shared subtyping (K2) -/

/-- **K2.** A BC shared comparison from a well-formed source survives
    resolution of both sides by any symbol facts. -/
theorem ResolvedSharedSubtype.of_sharedSubtype {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γ : LftCtx} (S : SymbolFacts) {v w : BC.Value}
    (h : BC.SharedSubtype D Δ Γ v w) (hw : v.WellFormed D Δ) :
    ResolvedSharedSubtype D Δ Γ S v w := by
  have hw' := (h.wellFormed_iff hD).mp hw
  unfold ResolvedSharedSubtype
  refine BC.SharedSubtype.rec
    (motive_1 := fun Γ v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      BC.SharedSubtype D Δ Γ (S.resolve v) (S.resolve w))
    (motive_2 := fun Γ p v w _ => v.WellFormed D Δ → w.WellFormed D Δ →
      BC.SharedSubtypeV D Δ Γ p (S.resolve v) (S.resolve w))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowDeadRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanLeft
    ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?ifThenElseElim
    ?covariant ?contravariant ?invariant h hw hw'
  case refl =>
    intro Γ v w he _ _
    subst he
    exact .refl rfl
  case transRule =>
    intro Γ v u w h₀ _ ih₀ ih₁ hw hw'
    have hwu := (h₀.wellFormed_iff hD).mp hw
    exact .transRule (ih₀ hw hwu) (ih₁ hwu hw')
  case literalValue =>
    intro Γ v w lit he₀ he₁ _ _
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      simp only [BC.Literal.Val.toType, SymbolFacts.resolve]
      exact .literalValue rfl rfl
    | u32 n =>
      simp only [BC.Literal.Val.toType, SymbolFacts.resolve]
      exact .literalValue rfl rfl
    | i32 n =>
      simp only [BC.Literal.Val.toType, SymbolFacts.resolve]
      exact .literalValue rfl rfl
  case mutBorrow =>
    intro Γ v w α β p p' c c' he₀ he₁ hl hp _ ih hw hw'
    subst he₀; subst he₁
    simp only [BC.Value.WellFormed] at hw hw'
    simp only [SymbolFacts.resolve]
    exact .mutBorrow rfl rfl hl (S.compat_resolve_both hw.2.1 hw'.2.1 hp)
      (ih hw.2.2 hw'.2.2)
  case shrBorrow =>
    intro Γ v w α β τ τ' he₀ he₁ hl _ ih hw hw'
    subst he₀; subst he₁
    simp only [BC.Value.WellFormed] at hw hw'
    simp only [SymbolFacts.resolve]
    exact .shrBorrow rfl rfl hl (ih hw hw')
  case mutLoan =>
    intro Γ v w α β τ τ' he₀ he₁ hl _ ih hw hw'
    subst he₀; subst he₁
    simp only [BC.Value.WellFormed] at hw hw'
    simp only [SymbolFacts.resolve]
    exact .mutLoan rfl rfl hl (ih hw hw')
  case shrLoan =>
    intro Γ v w α β τ τ' he₀ he₁ _ ih hw hw'
    subst he₀; subst he₁
    simp only [BC.Value.WellFormed] at hw hw'
    simp only [SymbolFacts.resolve]
    exact .shrLoan rfl rfl (ih hw hw')
  case resBorrow =>
    intro Γ v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ _ hf ih hw hw'
    subst he₀; subst he₁
    simp only [BC.Value.WellFormed] at hw hw'
    simp only [SymbolFacts.resolve]
    exact .resBorrow rfl rfl hl₀ hl₁ (ih hw.2.1 hw'.2.1)
      (S.compat_resolve_both hw.2.2 hw'.2.2 hf)
  case resBorrowActivate =>
    intro Γ v w α β p f he₀ he₁ hd _ _
    subst he₀; subst he₁
    simp only [SymbolFacts.resolve]
    exact .resBorrowActivate rfl rfl hd
  case resBorrowDeadRight =>
    intro Γ v w α β p f he₀ he₁ hd _ _
    subst he₀; subst he₁
    simp only [SymbolFacts.resolve]
    exact .resBorrowDeadRight rfl rfl hd
  case resLoan =>
    intro Γ v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp _ _ ihc ihf hw hw'
    subst he₀; subst he₁
    simp only [BC.Value.WellFormed] at hw hw'
    simp only [SymbolFacts.resolve]
    exact .resLoan rfl rfl hl₀ hl₁
      (S.compat_resolve_both hw.2.2.1 hw'.2.2.1 hp)
      (ihc hw.2.2.2.1 hw'.2.2.2.1) (ihf hw.2.2.2.2 hw'.2.2.2.2)
  case resLoanActivate =>
    intro Γ v w α β p c f he₀ he₁ hd hpc hcf hw _
    subst he₀; subst he₁
    simp only [BC.Value.WellFormed] at hw
    simp only [SymbolFacts.resolve]
    exact .resLoanActivate rfl rfl hd
      (S.compat_resolve_both hw.2.2.1 hw.2.2.2.1 hpc)
      (S.compat_resolve_both hw.2.2.2.1 hw.2.2.2.2 hcf)
  case resLoanDeadRight =>
    intro Γ v w α β p c f he₀ he₁ hd hpc hcf _ hw'
    subst he₀; subst he₁
    simp only [BC.Value.WellFormed] at hw'
    simp only [SymbolFacts.resolve]
    exact .resLoanDeadRight rfl rfl hd
      (S.compat_resolve_both hw'.2.2.1 hw'.2.2.2.1 hpc)
      (S.compat_resolve_both hw'.2.2.2.1 hw'.2.2.2.2 hcf)
  case box =>
    intro Γ v w τ τ' he₀ he₁ _ ih hw hw'
    subst he₀; subst he₁
    simp only [BC.Value.WellFormed] at hw hw'
    simp only [SymbolFacts.resolve]
    exact .box rfl rfl (ih hw hw')
  case tuple =>
    intro Γ v w vs ws he₀ he₁ hlen _ ih hw hw'
    subst he₀; subst he₁
    simp only [BC.Value.WellFormed] at hw hw'
    simp only [SymbolFacts.resolve]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
  case bot =>
    intro Γ v w τ τ_p he₀ he₁ hc hw _
    subst he₀; subst he₁
    simp only [SymbolFacts.resolve]
    exact .bot rfl rfl ((S.compat_resolve hw).symm.trans hc)
  case mutBorrowDeadRight =>
    intro Γ v w α p c he hd hc hw hw'
    subst he
    have hc' := S.compat_resolve_both hw hw' hc
    simp only [SymbolFacts.resolve] at hc' ⊢
    exact .mutBorrowDeadRight rfl hd hc'
  case shrBorrowDeadRight =>
    intro Γ v w α τ he hd hc hw hw'
    subst he
    have hc' := S.compat_resolve_both hw hw' hc
    simp only [SymbolFacts.resolve] at hc' ⊢
    exact .shrBorrowDeadRight rfl hd hc'
  case mutLoanDeadLeft =>
    intro Γ v w α τ τ' he₀ he₁ hd _ ih hw hw'
    subst he₀; subst he₁
    simp only [BC.Value.WellFormed] at hw
    simp only [SymbolFacts.resolve]
    exact .mutLoanDeadLeft rfl rfl hd (ih hw hw')
  case shrLoanLeft =>
    intro Γ v w α τ τ' he₀ he₁ _ ih hw hw'
    subst he₀; subst he₁
    simp only [BC.Value.WellFormed] at hw
    simp only [SymbolFacts.resolve]
    exact .shrLoanLeft rfl rfl (ih hw hw')
  case mutLoanRight =>
    intro Γ v w α τ τ' he₀ he₁ _ ih hw hw'
    subst he₀; subst he₁
    simp only [BC.Value.WellFormed] at hw'
    simp only [SymbolFacts.resolve]
    exact .mutLoanRight rfl rfl (ih hw hw')
  case shrLoanRight =>
    intro Γ v w α τ τ' he₀ he₁ _ ih hw hw'
    subst he₀; subst he₁
    simp only [BC.Value.WellFormed] at hw'
    simp only [SymbolFacts.resolve]
    exact .shrLoanRight rfl rfl (ih hw hw')
  case adt =>
    intro Γ v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen _ ih hw hw'
    subst he₀; subst he₁
    simp only [BC.Value.WellFormed] at hw hw'
    simp only [SymbolFacts.resolve]
    refine .adt rfl rfl hd hlenα hl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
  case cons =>
    intro Γ v w T n ts us vs ws he₀ he₁ hlent ht hlenv _ ih hw hw'
    subst he₀; subst he₁
    simp only [BC.Value.WellFormed] at hw hw'
    simp only [SymbolFacts.resolve]
    refine .cons rfl rfl hlent ht (by simpa using hlenv) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi)) (hw'.2.2 _ (List.getElem_mem (by omega)))
  case consAdt =>
    intro Γ v w T T_d n αs ts us vs fs he₀ he₁ hd hlenα hlent ht hn hf hlenv _ ih hw hw'
    subst he₀; subst he₁; subst hf
    have hargs := (BC.Value.WellFormed.adt_iff.mp hw').2
    have hvals := (BC.Value.WellFormed.cons_iff.mp hw).2.2
    simp only [SymbolFacts.resolve]
    refine .consAdt rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (S.compat_resolve (hargs _ (List.getElem_mem (by omega))))
    · simpa only [List.length_map, BC.TypeDecl.fieldTypes] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := BC.TypeDecl.fieldTypes_wellFormed hD hd hw' i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield
      have hbridge := (SymbolFacts.fieldTypes_resolve_subtypes hD S hd hw' hn i hk Γ ∅).1
      have hshared := hbridge.toShared hD (S.wellFormed_resolve hD hfield)
      simpa only [List.getElem_map] using BC.SharedSubtype.transRule hren hshared
  case adtStruct =>
    intro Γ v w T T_d αs ts us vs fs he₀ he₁ hd hlenα hone hlent ht hf hlenv _ ih hw hw'
    subst he₀; subst he₁; subst hf
    have hargs := (BC.Value.WellFormed.adt_iff.mp hw).2
    have hvals := (BC.Value.WellFormed.cons_iff.mp hw').2.2
    have hn : 0 < T_d.constructors.length := by omega
    simp only [SymbolFacts.resolve]
    refine .adtStruct rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (S.compat_resolve (hargs _ (List.getElem_mem hi))).symm.trans (ht i hi)
    · simpa only [List.length_map, BC.TypeDecl.fieldTypes] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hi
      have hfield := BC.TypeDecl.fieldTypes_wellFormed hD hd hw i hk
      have hren := ih i hk hfield (hvals _ (List.getElem_mem (by omega)))
      have hbridge := (SymbolFacts.fieldTypes_resolve_subtypes hD S hd hw hn i hk Γ ∅).2
      have hfield' := (hbridge.wellFormed_iff hD).mpr (S.wellFormed_resolve hD hfield)
      have hshared := hbridge.toShared hD hfield'
      simpa only [List.getElem_map] using BC.SharedSubtype.transRule hshared hren
  case symbolicElim =>
    intro Γ v w s l he₀ he₁ _ _
    subst he₀; subst he₁
    simp only [SymbolFacts.resolve]
    exact .symbolicElim rfl rfl
  case symbolicSubtype =>
    intro Γ v w s l l' he₀ he₁ ht _ _ _
    subst he₀; subst he₁
    simp only [SymbolFacts.resolve]
    exact .symbolicSubtype rfl rfl ht
  case ifThenElse =>
    intro Γ v w v₀ v₁ w₀ w₁ s he₀ he₁ _ _ ih₀ ih₁ hw hw'
    subst he₀; subst he₁
    simp only [BC.Value.WellFormed] at hw hw'
    cases hg : S.guard s with
    | none =>
        simp only [SymbolFacts.resolve, hg]
        exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1) (ih₁ hw.2.2 hw'.2.2)
    | some b =>
        cases b with
        | true =>
            simp only [SymbolFacts.resolve, hg]
            exact ih₀ hw.2.1 hw'.2.1
        | false =>
            simp only [SymbolFacts.resolve, hg]
            exact ih₁ hw.2.2 hw'.2.2
  case ifThenElseElim =>
    intro Γ v w v₀ v₁ s he _ _ ih₀ ih₁ hw hw'
    subst he
    simp only [BC.Value.WellFormed] at hw
    cases hg : S.guard s with
    | none =>
        simp only [SymbolFacts.resolve, hg]
        exact .ifThenElseElim rfl (ih₀ hw.2.1 hw') (ih₁ hw.2.2 hw')
    | some b =>
        cases b with
        | true =>
            simp only [SymbolFacts.resolve, hg]
            exact ih₀ hw.2.1 hw'
        | false =>
            simp only [SymbolFacts.resolve, hg]
            exact ih₁ hw.2.2 hw'
  case covariant =>
    intro Γ v w _ ih hw hw'
    exact .covariant (ih hw hw')
  case contravariant =>
    intro Γ v w _ ih hw hw'
    exact .contravariant (ih hw' hw)
  case invariant =>
    intro Γ v w _ _ ih₀ ih₁ hw hw'
    exact .invariant (ih₀ hw hw') (ih₁ hw' hw)

/-! ### Resolution and lifetime ending -/

/-- Resolution commutes with BC lifetime ending: ending relates the resolved
    types whenever it relates the raw ones. Guards are untouched by ending, so a
    known conditional selects corresponding branches on both sides. -/
theorem SymbolFacts.endLifetimes_resolve {D : BC.DeclCtx} {Ξ : LftCtx} (S : SymbolFacts)
    {τ τ' : BC.Value} (h : τ.EndLifetimes D Ξ τ') :
    (S.resolve τ).EndLifetimes D Ξ (S.resolve τ') := by
  induction h with
  | lit he he' => subst_vars; simp only [SymbolFacts.resolve]; exact .lit rfl rfl
  | var he he' => subst_vars; simp only [SymbolFacts.resolve]; exact .var rfl rfl
  | tuple he he' hlen _ ih =>
      subst_vars
      simp only [SymbolFacts.resolve]
      exact .tuple rfl rfl (by simp [hlen])
        (fun i hi => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi))
  | adt he he' hlen _ ih =>
      subst_vars
      simp only [SymbolFacts.resolve]
      exact .adt rfl rfl (by simp [hlen])
        (fun j hj => by
          simp only [List.getElem_map]
          exact ih j (by simpa using hj))
  | cons he he' hlenτ hc hlenυ _ ih =>
      subst_vars
      simp only [SymbolFacts.resolve]
      exact .cons rfl rfl hlenτ hc (by simp [hlenυ])
        (fun k hk => by
          simp only [List.getElem_map]
          exact ih k (by simpa using hk))
  | mutBorrowDead he he' hd _ _ ihp ihc =>
      subst_vars; simp only [SymbolFacts.resolve]; exact .mutBorrowDead rfl rfl hd ihp ihc
  | mutBorrowLive he he' hl _ _ ihp ihc =>
      subst_vars; simp only [SymbolFacts.resolve]; exact .mutBorrowLive rfl rfl hl ihp ihc
  | shrBorrowDead he he' hd _ ih =>
      subst_vars; simp only [SymbolFacts.resolve]; exact .shrBorrowDead rfl rfl hd ih
  | shrBorrowLive he he' hl _ ih =>
      subst_vars; simp only [SymbolFacts.resolve]; exact .shrBorrowLive rfl rfl hl ih
  | mutLoanDead he he' hd _ ih =>
      subst_vars; simp only [SymbolFacts.resolve]; exact .mutLoanDead rfl rfl hd ih
  | mutLoanLive he he' hl _ ih =>
      subst_vars; simp only [SymbolFacts.resolve]; exact .mutLoanLive rfl rfl hl ih
  | shrLoanDead he he' hd _ ih =>
      subst_vars; simp only [SymbolFacts.resolve]; exact .shrLoanDead rfl rfl hd ih
  | shrLoanLive he he' hl _ ih =>
      subst_vars; simp only [SymbolFacts.resolve]; exact .shrLoanLive rfl rfl hl ih
  | resBorrow he he' hα hβ _ _ ihp ihf =>
      subst_vars; simp only [SymbolFacts.resolve]; exact .resBorrow rfl rfl rfl rfl ihp ihf
  | resLoan he he' hα hβ _ _ _ ihp ihc ihf =>
      subst_vars; simp only [SymbolFacts.resolve]; exact .resLoan rfl rfl rfl rfl ihp ihc ihf
  | box he he' _ ih =>
      subst_vars; simp only [SymbolFacts.resolve]; exact .box rfl rfl ih
  | bot he he' hc =>
      subst_vars; simp only [SymbolFacts.resolve]; exact .bot rfl rfl hc
  | symbolic he he' =>
      subst_vars; simp only [SymbolFacts.resolve]; exact .symbolic rfl rfl
  | @ifThenElse _ _ τ₀ τ₁ τ'₀ τ'₁ s he he' _ _ ih₀ ih₁ =>
      subst_vars
      simp only [SymbolFacts.resolve]
      cases hg : SymbolFacts.guard S s with
      | none => exact .ifThenElse rfl rfl ih₀ ih₁
      | some b =>
          cases b with
          | true => exact ih₀
          | false => exact ih₁

/-- Resolved shared comparisons are transported by BC lifetime ending. -/
theorem ResolvedSharedSubtype.endLifetimes {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γ Γ' Ξ : LftCtx} {S : SymbolFacts} (hctx : BC.EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value} (h : ResolvedSharedSubtype D Δ Γ S τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ) (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) : ResolvedSharedSubtype D Δ Γ' S τ'₀ τ'₁ :=
  BC.SharedSubtype.endLifetimes hD hctx h (S.wellFormed_resolve hD hw)
    (S.endLifetimes_resolve h₀) (S.endLifetimes_resolve h₁)

/-- Resolved shared comparisons are transported by BC lifetime ending, using
raw well-formedness of the comparison target. -/
theorem ResolvedSharedSubtype.endLifetimes_of_target {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γ Γ' Ξ : LftCtx} {S : SymbolFacts} (hctx : BC.EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value} (h : ResolvedSharedSubtype D Δ Γ S τ₀ τ₁)
    (hw : τ₁.WellFormed D Δ) (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) : ResolvedSharedSubtype D Δ Γ' S τ'₀ τ'₁ :=
  BC.SharedSubtype.endLifetimes hD hctx h
    ((BC.SharedSubtype.wellFormed_iff hD h).mpr (S.wellFormed_resolve hD hw))
    (S.endLifetimes_resolve h₀) (S.endLifetimes_resolve h₁)

/-- A resolved shared comparison between raw well-formed types relates their
raw shapes. -/
theorem ResolvedSharedSubtype.toShape {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {S : SymbolFacts} {τ τ' : BC.Value} (hw : τ.WellFormed D Δ) (hw' : τ'.WellFormed D Δ)
    (h : ResolvedSharedSubtype D Δ Γ S τ τ') : τ.shape = τ'.shape :=
  (S.compat_resolve hw).toShape.trans
    ((BC.SharedSubtype.toShape h).trans (S.compat_resolve hw').toShape.symm)

/-- Raw target well-formedness of a resolved shared comparison makes the
resolved source well-formed. -/
theorem ResolvedSharedSubtype.wellFormed_resolve_source {D : BC.DeclCtx}
    (hD : D.WellFormed) {Δ : BC.TyVarCtx} {Γ : LftCtx} {S : SymbolFacts}
    {τ τ' : BC.Value} (h : ResolvedSharedSubtype D Δ Γ S τ τ')
    (hw' : τ'.WellFormed D Δ) : (S.resolve τ).WellFormed D Δ :=
  (BC.SharedSubtype.wellFormed_iff hD h).mpr (S.wellFormed_resolve hD hw')

/-- A resolved shared comparison extends by a raw BC shared step out of a
well-formed middle type. -/
theorem ResolvedSharedSubtype.trans_raw {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γ : LftCtx} {S : SymbolFacts} {τ₀ τ₁ τ₂ : BC.Value}
    (h : ResolvedSharedSubtype D Δ Γ S τ₀ τ₁) (h' : BC.SharedSubtype D Δ Γ τ₁ τ₂)
    (hw : τ₁.WellFormed D Δ) : ResolvedSharedSubtype D Δ Γ S τ₀ τ₂ :=
  BC.SharedSubtype.transRule h (ResolvedSharedSubtype.of_sharedSubtype hD S h' hw)

/-- A resolved comparison into a mutable loan yields one into its payload once
the loan lifetime is killed. -/
theorem ResolvedSharedSubtype.mutLoan_payload {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : LftCtx} {S : SymbolFacts} {τ f : BC.Value} {β : Option BC.Lifetime}
    (h : ResolvedSharedSubtype D Δ Γ S τ (.mutLoan β f)) :
    ResolvedSharedSubtype D Δ (Γ.kill β) S τ f :=
  BC.SharedSubtype.transRule (BC.SharedSubtype.mono (BC.Ctx.Le.kill_self _ β) h)
    (.mutLoanDeadLeft (by simp only [SymbolFacts.resolve]) rfl (BC.LftDead.killed _ _)
      (.refl rfl))

/-- Resolution leaves literal types unchanged, so a raw literal comparison is a
resolved one. -/
theorem ResolvedSharedSubtype.of_lit {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {S : SymbolFacts} {a b : BC.Literal.Ty}
    (h : BC.SharedSubtype D Δ Γ (.lit a) (.lit b)) :
    ResolvedSharedSubtype D Δ Γ S (.lit a) (.lit b) := by
  simpa only [ResolvedSharedSubtype, SymbolFacts.resolve] using h

/-- A raw BC shared comparison into a well-formed target is a resolved one. -/
theorem ResolvedSharedSubtype.of_sharedSubtype_target {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γ : LftCtx} {S : SymbolFacts} {τ τ' : BC.Value}
    (h : BC.SharedSubtype D Δ Γ τ τ') (hw : τ'.WellFormed D Δ) :
    ResolvedSharedSubtype D Δ Γ S τ τ' :=
  ResolvedSharedSubtype.of_sharedSubtype hD S h ((BC.SharedSubtype.wellFormed_iff hD h).mpr hw)

end BorrowCheck.LLBCA

end
