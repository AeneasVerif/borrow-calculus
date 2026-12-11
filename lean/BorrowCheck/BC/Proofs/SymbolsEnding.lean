module

public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.Proofs.SymbolsCompat
public import BorrowCheck.BC.Proofs.Reorganization

@[expose] public section

namespace BorrowCheck.BC

theorem Ty.EndLifetimes.substSymbolicIds {D : DeclCtx} {Γ : LftCtx}
    {v w : Ty} (h : EndLifetimes D Γ v w) (ρ : SymbolicId → SymbolicId) :
    EndLifetimes D Γ (v.substSymbolicIds ρ) (w.substSymbolicIds ρ) := by
  induction h with
  | lit hv hw =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .lit rfl rfl
  | var hv hw =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .var rfl rfl
  | symbolic hv hw =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .symbolic rfl rfl
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | @fnPtr Γ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs hv hw hfr hΓ' hlen hlen' _ hcl _ hcl₀ hclC hC
      ihs ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      refine .fnPtrOld (τs'' := τs''.map (Ty.substSymbolicIds ρ)) (τ''₀ := τ''₀.substSymbolicIds ρ) rfl rfl ?_ hΓ'
        (by simpa only [List.length_map] using hlen)
        (by simpa only [List.length_map] using hlen') ?_ ?_ ?_ ?_ hclC hC
      · have he : Ty.fnPtr n C (τs.map (Ty.substSymbolicIds ρ)) (τ₀.substSymbolicIds ρ) =
            (Ty.fnPtr n C τs τ₀).substSymbolicIds ρ := by simp only [Ty.substSymbolicIds]
        rw [he, Ty.lifetimes_substSymbolicIds]
        exact hfr
      · intro k hk
        have hk' : k < τs.length := by simpa only [List.length_map] using hk
        simpa only [List.getElem_map, Ty.substSymbolicIds_openBody] using ihs k hk'
      · intro k hk
        have hk' : k < τs.length := by simpa only [List.length_map] using hk
        simp only [List.getElem_map, hcl k hk', Ty.substSymbolicIds_closeBody]
      · simpa only [Ty.substSymbolicIds_openBody] using ih
      · rw [hcl₀, Ty.substSymbolicIds_closeBody]
  | @adt _ _ _ _ _ _ τs τs' hv hw hlenα hα hlen hs ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      refine .adt rfl rfl hlenα hα (by simpa only [List.length_map] using hlen) ?_
      intro j hj
      have hj' : j < τs.length := by simpa only [List.length_map] using hj
      simpa only [List.getElem_map] using ih j hj'
  | cons hv hw hlenτ hc hlenυ hs ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      refine .cons rfl rfl hlenτ hc
        (by simpa only [List.length_map] using hlenυ) ?_
      intro i hi
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi)
  | mutBorrowDead hv hw hd hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .mutBorrowDead rfl rfl hd ihp ihc
  | mutBorrowLive hv hw hl hp hc ihp ihc =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .mutBorrowLive rfl rfl hl ihp ihc
  | shrBorrowDead hv hw hd hs ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .shrBorrowDead rfl rfl hd ih
  | shrBorrowLive hv hw hl hs ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .shrBorrowLive rfl rfl hl ih
  | mutLoanDead hv hw hd hs ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .mutLoanDead rfl rfl hd ih
  | mutLoanLive hv hw hl hs ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .mutLoanLive rfl rfl hl ih
  | shrLoanDead hv hw hd hs ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .shrLoanDead rfl rfl hd ih
  | shrLoanLive hv hw hl hs ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .shrLoanLive rfl rfl hl ih
  | resBorrow hv hw ha hb hp hf ihp ihf =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .resBorrow rfl rfl ha hb ihp ihf
  | resLoan hv hw ha hb hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .resLoan rfl rfl ha hb ihp ihc ihf
  | box hv hw hs ih =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .box rfl rfl ih
  | bot hv hw hc =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .bot rfl rfl hc
  | ifThenElse hv hw ht hf iht ihf =>
      subst hv; subst hw
      simp only [Ty.substSymbolicIds]
      exact .ifThenElse rfl rfl iht ihf
  | @variants _ _ _ T τs τs' V V' hv hw hlenτ hτs hV hnone hlenυ hs ih =>
      subst hv; subst hw
      rw [Ty.substSymbolicIds_variants, Ty.substSymbolicIds_variants]
      refine .variants rfl rfl hlenτ hτs (by simpa only [List.length_map] using hV) ?_ ?_ ?_
      · intro n
        rw [Variants.lookup_map_optMap_eq_none, Variants.lookup_map_optMap_eq_none]
        exact hnone n
      · intro n υs υs' ⟨h₁, h₂⟩
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₁
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₂
        simpa only [List.length_map] using hlenυ n υs₀ υs₀' ⟨h₀, h₀'⟩
      · intro n υs υs' ⟨h₁, h₂⟩ k hk hk'
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₁
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h₂
        simpa only [List.getElem_map] using ih n υs₀ υs₀' ⟨h₀, h₀'⟩ k
          (by simpa only [List.length_map] using hk) (by simpa only [List.length_map] using hk')

theorem Env.EndLifetimes.substSymbolicIds {D : DeclCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : EndLifetimes D Γ Ω Ω') (ρ : SymbolicId → SymbolicId) :
    EndLifetimes D Γ (Ω.substSymbolicIds ρ) (Ω'.substSymbolicIds ρ) := by
  unfold EndLifetimes Env.substSymbolicIds at *
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih => exact .cons ⟨hp.1, hp.2.substSymbolicIds ρ⟩ ih

theorem Ty.Endable.substSymbolicIdsRec {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Ty} (h : v.Endable D Δ Γ) (hD : D.WellFormed)
    (hw : v.WellFormedL D Δ) (hc : v.Closed)
    (ρ : SymbolicId → SymbolicId) :
    (v.substSymbolicIds ρ).Endable D Δ Γ := by
  have hρ : ∀ {Δ : TyVarCtx} {τ : Ty}, τ.WellFormedL D Δ → τ.LCv [] →
      Compat D τ (τ.substSymbolicIds ρ) := fun hw hl => hw.compat_substSymbolicIds hl ρ
  induction h with
  | lit hv =>
      subst hv
      simp only [Ty.substSymbolicIds]
      exact .lit rfl
  | var hv =>
      subst hv
      simp only [Ty.substSymbolicIds]
      exact .var rfl
  | @tuple v τs hv hs ih =>
      subst hv
      simp only [Ty.WellFormedL.tuple_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
      simp only [Ty.substSymbolicIds]
      refine .tuple rfl fun i hi => ?_
      have hi' : i < τs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using
        ih i hi' (hw _ (List.getElem_mem hi')) (hc _ (List.getElem_mem hi'))
  | mutBorrow hv hd hs ih =>
      subst hv
      simp only [Ty.WellFormedL.mutBorrow_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.substSymbolicIds]
      exact .mutBorrow rfl
        (fun hdead => (hd hdead).substSymbolicIds_of_compatRec hD hρ hw.2.2 hc.2.2 hc.2.1)
        (ih hw.2.2 hc.2.2)
  | shrBorrow hv =>
      subst hv
      simp only [Ty.substSymbolicIds]
      exact .shrBorrow rfl
  | mutLoan hv hs ih =>
      subst hv
      simp only [Ty.WellFormedL.mutLoan_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.substSymbolicIds]
      exact .mutLoan rfl (ih hw hc.2)
  | shrLoan hv hs ih =>
      subst hv
      simp only [Ty.WellFormedL.shrLoan_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.substSymbolicIds]
      exact .shrLoan rfl (ih hw hc.2)
  | resBorrow hv hp hd ih =>
      subst hv
      simp only [Ty.WellFormedL.resBorrow_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.substSymbolicIds]
      exact .resBorrow rfl (ih hw.2.1 hc.2.1)
        (fun hdead => (hd hdead).substSymbolicIds_of_compatRec hD hρ hw.2.1 hc.2.1 hc.2.2.2)
  | @resLoan v α β τ_p τ_c τ_f hv hsc hsf hd ihc ihf =>
      subst hv
      simp only [Ty.WellFormedL.resLoan_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.substSymbolicIds]
      refine .resLoan rfl (ihc hw.2.2.2.1 hc.2.2.1) (ihf hw.2.2.2.2 hc.2.2.2.2) ?_
      intro hdead
      have hwm : (Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c).WellFormedL D Δ :=
        Ty.WellFormedL.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩
      have hcm : (Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c).Closed :=
        ⟨hc.1, hc.2.1, hc.2.2.1⟩
      have hf := Forgettable.of_subtype (inside := false) (hd hdead) (.bot rfl)
      have hf' := hf.substSymbolicIds_of_compatRec hD hρ hwm hcm
      simp only [Ty.substSymbolicIds] at hf'
      exact .botOld rfl rfl hf' (.refl) nofun
  | box hv hs ih =>
      subst hv
      simp only [Ty.WellFormedL.box_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.substSymbolicIds]
      exact .box rfl (ih hw hc)
  | bot hv =>
      subst hv
      simp only [Ty.substSymbolicIds]
      exact .bot rfl
  | fnPtr hv =>
      subst hv
      simp only [Ty.substSymbolicIds]
      exact .fnPtr rfl
  | adtPending hv hd hp hf =>
      subst hv
      simp only [Ty.substSymbolicIds]
      exact .adtPending rfl hd hp (by
        simpa only [Ty.substSymbolicIds] using hf.substSymbolicIds_of_compatRec hD hρ hw hc)
  | @adt v T T_d αs τs hv hd hnp hsel ih =>
      subst hv
      simp only [Ty.substSymbolicIds]
      refine .adt rfl hd hnp fun j hj hfj => ?_
      have hj' : j < τs.length := by simpa only [List.length_map] using hj
      simpa only [List.getElem_map] using
        ih j hj' hfj ((Ty.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem hj'))
          (Tys.LC_iff.mp hc.2 _ (List.getElem_mem hj'))
  | @cons v T n τs υs hv hs ih =>
      subst hv
      simp only [Ty.substSymbolicIds]
      refine .cons rfl fun k hk => ?_
      have hk' : k < υs.length := by simpa only [List.length_map] using hk
      simpa only [List.getElem_map] using
        ih k hk' ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk'))
          (Tys.LC_iff.mp hc.2 _ (List.getElem_mem hk'))
  | symbolic hv =>
      subst hv
      simp only [Ty.substSymbolicIds]
      exact .symbolic rfl
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      simp only [Ty.WellFormedL.ifThenElse_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.substSymbolicIds]
      exact .ifThenElse rfl (ih₀ hw.2.1 hc.1) (ih₁ hw.2.2 hc.2)
  | @variants v T τs V hv hs ih =>
      subst hv
      have hwV := (Ty.WellFormedL.variants_iff.mp hw).2.2
      simp only [Ty.Closed, Ty.ClosedIn, Variants.LC_iff] at hc
      rw [Ty.substSymbolicIds_variants]
      refine .variants rfl fun n υs hn k hk => ?_
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn
      have hk' : k < υs₀.length := by simpa only [List.length_map] using hk
      have hm := List.getElem_mem hk'
      simpa only [List.getElem_map] using
        ih n υs₀ h₀ k hk' (hwV _ (Variants.lookup_mem h₀) _ hm) (hc.2 _ (Variants.lookup_mem h₀)
            _ hm)

theorem Ty.Endable.substSymbolicIds {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Ty} (h : v.Endable D Δ Γ) (hD : D.WellFormed)
    (hw : v.WellFormed D Δ) (ρ : SymbolicId → SymbolicId) :
    (v.substSymbolicIds ρ).Endable D Δ Γ :=
  h.substSymbolicIdsRec hD hw.toL hw.closed ρ

theorem Env.Endable.substSymbolicIdsRec {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : Env.Endable D Δ Γ Ω) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ) (hc : ∀ p ∈ Ω.bindings, p.2.Closed)
    (ρ : SymbolicId → SymbolicId) :
    Env.Endable D Δ Γ (Ω.substSymbolicIds ρ) := by
  intro x τ hp
  obtain ⟨⟨y, υ⟩, hq, he⟩ := List.mem_map.mp hp
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact (h y υ hq).substSymbolicIdsRec hD (hw _ hq) (hc _ hq) ρ

theorem Env.Endable.substSymbolicIds {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : Env.Endable D Δ Γ Ω) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) (ρ : SymbolicId → SymbolicId) :
    Env.Endable D Δ Γ (Ω.substSymbolicIds ρ) := by
  intro x τ hp
  obtain ⟨⟨y, υ⟩, hq, he⟩ := List.mem_map.mp hp
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact (h y υ hq).substSymbolicIds hD (hw _ hq) ρ

end BorrowCheck.BC
