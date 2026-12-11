module

public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.HR.ClosedRec
public import BorrowCheck.BC.Proofs.Transitivity
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.LftMorph
public import BorrowCheck.BC.Proofs.ReplaceDeadSubst
public import BorrowCheck.Tactics.LCv

@[expose] public section

namespace BorrowCheck.BC

/-- Unfold the recursive well-formedness of a value at its head constructor. -/
local macro "unfold_wfr" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Ty.WellFormedL.tuple_iff, Ty.WellFormedL.mutBorrow_iff,
    Ty.WellFormedL.shrBorrow_iff, Ty.WellFormedL.mutLoan_iff,
    Ty.WellFormedL.shrLoan_iff, Ty.WellFormedL.box_iff,
    Ty.WellFormedL.resLoan_iff, Ty.WellFormedL.resBorrow_iff,
    Ty.WellFormedL.bot_iff, Ty.WellFormedL.ifThenElse_iff,
    Ty.WellFormedL.adt_iff, Ty.WellFormedL.cons_iff] at $hs*)

private theorem symbolicIds_empty_of_mem {vs : List Ty}
    (hs : vs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅ = ∅)
    {v : Ty} (hv : v ∈ vs) : v.symbolicIds = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hmem
  have h : s ∈ vs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅ := by
    rw [mem_foldl_union]
    exact Or.inr ⟨v, hv, hmem⟩
  simp only [hs, Finset.notMem_empty] at h

private theorem tyArg_substSymbolicIds (T_d : TypeDecl) (τs : List Ty)
    (ρ : SymbolicId → SymbolicId) (a : String) :
    ((T_d.tyArg τs a).getD (.var a)).substSymbolicIds ρ =
      (T_d.tyArg (τs.map (Ty.substSymbolicIds ρ)) a).getD (.var a) := by
  unfold TypeDecl.tyArg
  cases T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [Ty.substSymbolicIds]
  | some i =>
      simp only [List.getElem?_map]
      cases τs[i]? with
      | none => simp [Ty.substSymbolicIds]
      | some v => rfl

theorem Ty.substSymbolicIds_shiftLft (ρ : SymbolicId → SymbolicId) (τ : Ty) :
    ∀ c, (τ.shiftLft c).substSymbolicIds ρ = (τ.substSymbolicIds ρ).shiftLft c := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ c, (τ.shiftLft c).substSymbolicIds ρ = (τ.substSymbolicIds ρ).shiftLft c)
    (motive_2 := fun vs => ∀ c, (vs.map (Ty.shiftLft c)).map (Ty.substSymbolicIds ρ) =
      (vs.map (Ty.substSymbolicIds ρ)).map (Ty.shiftLft c))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ c, (υs.map (Ty.shiftLft c)).map
                            (Ty.substSymbolicIds ρ) =
      (υs.map (Ty.substSymbolicIds ρ)).map (Ty.shiftLft c))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ c, (υs.map (Ty.shiftLft c)).map
                              (Ty.substSymbolicIds ρ) =
      (υs.map (Ty.substSymbolicIds ρ)).map (Ty.shiftLft c))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.shiftLft, Ty.substSymbolicIds]
  case tuple =>
    intro vs ih c
    simp only [Ty.shiftLft, Ty.substSymbolicIds, ih]
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Ty.shiftLft, Ty.substSymbolicIds, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih c
    simp only [Ty.shiftLft, Ty.substSymbolicIds, ih]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Ty.shiftLft, Ty.substSymbolicIds, ihp, ihf]
  case resLoan =>
    intro α p q β f ihp ihq ihf c
    simp only [Ty.shiftLft, Ty.substSymbolicIds, ihp, ihq, ihf]
  case box =>
    intro v ih c
    simp only [Ty.shiftLft, Ty.substSymbolicIds, ih]
  case adt =>
    intro T αs vs ih c
    simp only [Ty.shiftLft, Ty.substSymbolicIds, ih]
  case cons =>
    intro T n vs ws ihv ihw c
    simp only [Ty.shiftLft, Ty.substSymbolicIds, ihw]
  case bot =>
    intro v ih c
    simp only [Ty.shiftLft, Ty.substSymbolicIds]
  case fnPtr =>
    intro n C vs v ihs ih c
    simp only [Ty.shiftLft, Ty.substSymbolicIds, ihs, ih]
  case ifThenElse =>
    intro s v w ihv ihw c
    simp only [Ty.shiftLft, Ty.substSymbolicIds, ihv, ihw]
  case variants =>
    intro T τs V _ ihV c
    rw [Ty.shiftLft_variants, Ty.substSymbolicIds_variants, Ty.substSymbolicIds_variants,
      Ty.shiftLft_variants, Variants.map_optMap_comm fun υs h => ihV υs h c]
  case nil => intro c; rfl
  case cons =>
    intro v vs ih ihs c
    simp only [List.map_cons, ih, ihs]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- Namespace substitution keeps a value locally closed. -/
theorem Ty.closedIn_substSymbolicIds (ρ : SymbolicId → SymbolicId) (τ : Ty) :
    ∀ A, τ.ClosedIn A → (τ.substSymbolicIds ρ).ClosedIn A := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ A, τ.ClosedIn A → (τ.substSymbolicIds ρ).ClosedIn A)
    (motive_2 := fun vs => ∀ A, Tys.ClosedIn A vs →
      Tys.ClosedIn A (vs.map (Ty.substSymbolicIds ρ)))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ A, Tys.ClosedIn A υs →
      Tys.ClosedIn A (υs.map (Ty.substSymbolicIds ρ)))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ A, Tys.ClosedIn A υs →
      Tys.ClosedIn A (υs.map (Ty.substSymbolicIds ρ)))
    (t := τ)
  case lit => intro _ A _; simp only [Ty.substSymbolicIds, Ty.ClosedIn]
  case var => intro _ A _; simp only [Ty.substSymbolicIds, Ty.ClosedIn]
  case symbolic => intro _ _ A _; simp only [Ty.substSymbolicIds, Ty.ClosedIn]
  case tuple =>
    intro vs ih A h
    simp only [Ty.substSymbolicIds, Ty.ClosedIn] at h ⊢
    exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Ty.substSymbolicIds, Ty.ClosedIn] at h ⊢
    exact ⟨h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow =>
    intro α v ih A h
    simp only [Ty.substSymbolicIds, Ty.ClosedIn] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case mutLoan =>
    intro α v ih A h
    simp only [Ty.substSymbolicIds, Ty.ClosedIn] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case shrLoan =>
    intro α v ih A h
    simp only [Ty.substSymbolicIds, Ty.ClosedIn] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Ty.substSymbolicIds, Ty.ClosedIn] at h ⊢
    exact ⟨h.1, ihp A h.2.1, h.2.2.1, ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Ty.substSymbolicIds, Ty.ClosedIn] at h ⊢
    exact ⟨h.1, ihp A h.2.1, ihq A h.2.2.1, h.2.2.2.1, ihf A h.2.2.2.2⟩
  case box =>
    intro v ih A h
    simp only [Ty.substSymbolicIds, Ty.ClosedIn] at h ⊢
    exact ih A h
  case adt =>
    intro T αs vs ih A h
    simp only [Ty.substSymbolicIds, Ty.ClosedIn] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case cons =>
    intro T n vs ws _ ihw A h
    simp only [Ty.substSymbolicIds, Ty.ClosedIn] at h ⊢
    exact ⟨h.1, ihw A h.2⟩
  case bot =>
    intro v _ A h
    simp only [Ty.substSymbolicIds, Ty.ClosedIn] at h ⊢
    exact h
  case fnPtr =>
    intro n C vs v ihs ih A h
    simp only [Ty.substSymbolicIds, Ty.ClosedIn] at h ⊢
    exact ⟨h.1, ihs (n :: A) h.2.1, ih (n :: A) h.2.2⟩
  case ifThenElse =>
    intro s v w ihv ihw A h
    simp only [Ty.substSymbolicIds, Ty.ClosedIn] at h ⊢
    exact ⟨ihv A h.1, ihw A h.2⟩
  case variants =>
    intro T τs V _ ihV A h
    rw [Ty.substSymbolicIds_variants]
    simp only [Ty.ClosedIn] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [Variants.closedIn_iff_tys] at h ⊢
    intro υs' hυs'
    obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
    exact ihV υs h₀ A (h.2 υs h₀)
  case nil => intro _ h; exact h
  case cons =>
    intro v vs ih ihs A h
    simp only [List.map_cons, Tys.ClosedIn] at h ⊢
    exact ⟨ih A h.1, ihs A h.2⟩
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

private theorem SubstWfOk.shiftLft {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs : List Ty} {ρ : SymbolicId → SymbolicId}
    (hok : SubstWfOk D T_d Δ τs (τs.map (Ty.substSymbolicIds ρ))) (c : Nat) :
    SubstWfOk D T_d Δ (τs.map (Ty.shiftLft c))
      ((τs.map (Ty.shiftLft c)).map (Ty.substSymbolicIds ρ)) := by
  have hcomm : (τs.map (Ty.shiftLft c)).map (Ty.substSymbolicIds ρ) =
      (τs.map (Ty.substSymbolicIds ρ)).map (Ty.shiftLft c) := by
    simp only [List.map_map, Function.comp_def, Ty.substSymbolicIds_shiftLft]
  rw [hcomm]
  refine ⟨hok.decls, by simpa using hok.len, by simpa using hok.len', ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact Ty.WellFormedL.shiftLft hok.decls u c (hok.args u hu)
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact Ty.WellFormedL.shiftLft hok.decls u c (hok.args' u hu)
  · simp only [List.map_map, Function.comp_def, Ty.shape_shiftLft]
    simpa only [List.map_map, Function.comp_def] using hok.shape
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    rw [Ty.shiftLft_of_LC u [] c (hok.closed u hu) (Nat.zero_le _)]
    exact hok.closed u hu
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    rw [Ty.shiftLft_of_LC u [] c (hok.closed' u hu) (Nat.zero_le _)]
    exact hok.closed' u hu

theorem SubstWfOk.compat {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs τs' : List Ty} (hok : SubstWfOk D T_d Δ τs τs') {αs : List (Option Lifetime)}
    {τ : Ty} (hwf : τ.WellFormedL D T_d.boundTyVarCtx) (hτc : τ.Closed) :
    Compat D (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs.map LftVar.ofOpt) τs') :=
  Compat.ofShapeRec
    (Ty.WellFormedL.substDecl hok.decls τ _ τs hok.len hok.args hwf hok.closed hτc)
    (Ty.WellFormedL.substDecl hok.decls τ _ τs' hok.len' hok.args' hwf hok.closed' hτc)
    (Ty.LC_substDecl τ [] _ τs hτc (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)
      (Tys.LC_iff.mpr hok.closed))
    (Ty.LC_substDecl τ [] _ τs' hτc (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)
      (Tys.LC_iff.mpr hok.closed'))
    (Ty.shape_substDecl hok.shape τ)

/-- Renaming symbolic ids commutes with mapping the optional free lifetimes. -/
theorem Ty.substSymbolicIds_mapOptLifetimes (σ : SymbolicId → SymbolicId)
    (g : Option Lifetime → Option Lifetime) (v : Ty) :
    (v.mapOptLifetimes g).substSymbolicIds σ = (v.substSymbolicIds σ).mapOptLifetimes g := by
  induction v using Ty.induct with
  | lit => simp only [Ty.mapOptLifetimes, Ty.substSymbolicIds]
  | var => simp only [Ty.mapOptLifetimes, Ty.substSymbolicIds]
  | tuple vs ih =>
      simp only [Ty.mapOptLifetimes, Ty.substSymbolicIds, List.map_map, Ty.tuple.injEq]
      exact List.map_congr_left fun v hv => ih v hv
  | mutBorrow α p c ihp ihc => simp only [Ty.mapOptLifetimes, Ty.substSymbolicIds, ihp, ihc]
  | shrBorrow α v ih => simp only [Ty.mapOptLifetimes, Ty.substSymbolicIds, ih]
  | mutLoan α v ih => simp only [Ty.mapOptLifetimes, Ty.substSymbolicIds, ih]
  | shrLoan α v ih => simp only [Ty.mapOptLifetimes, Ty.substSymbolicIds, ih]
  | resBorrow α p β f ihp ihf => simp only [Ty.mapOptLifetimes, Ty.substSymbolicIds, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimes, Ty.substSymbolicIds, ihp, ihc, ihf]
  | box v ih => simp only [Ty.mapOptLifetimes, Ty.substSymbolicIds, ih]
  | adt T αs vs ih =>
      simp only [Ty.mapOptLifetimes, Ty.substSymbolicIds, List.map_map, Ty.adt.injEq,
        true_and]
      exact List.map_congr_left fun v hv => ih v hv
  | cons T n ts vs iht ihv =>
      simp only [Ty.mapOptLifetimes, Ty.substSymbolicIds, List.map_map, Ty.cons.injEq,
        true_and]
      exact List.map_congr_left fun v hv => ihv v hv
  | bot v _ => simp only [Ty.mapOptLifetimes, Ty.substSymbolicIds]
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.mapOptLifetimes, Ty.substSymbolicIds, List.map_map, Ty.fnPtr.injEq,
        true_and, ih]
      exact ⟨List.map_congr_left fun v hv => ihs v hv, trivial⟩
  | symbolic s l => simp only [Ty.mapOptLifetimes, Ty.substSymbolicIds]
  | ifThenElse s a b iha ihb => simp only [Ty.mapOptLifetimes, Ty.substSymbolicIds, iha, ihb]
  | variants T τs V _ ihV =>
      rw [Ty.mapOptLifetimes_variants, Ty.substSymbolicIds_variants, Ty.substSymbolicIds_variants,
        Ty.mapOptLifetimes_variants]
      congr 1
      refine Variants.map_optMap_comm fun υs h => ?_
      simp only [List.map_map]
      exact List.map_congr_left fun υ hυ => ihV υs h υ hυ

/-- Namespace substitution commutes with declaration instantiation up to
    compatible layout annotations, not as literal equality. -/
theorem Ty.substDecl_substSymbolicIds_layoutEquivalent
    {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (ρ : SymbolicId → SymbolicId)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Ty.substSymbolicIds ρ)))
    {τ : Ty} (hw : τ.WellFormedL D T_d.boundTyVarCtx) (hc : τ.Closed)
    (hs : τ.symbolicIds = ∅) :
    LayoutEquivalent D ((τ.substDecl T_d (αs.map LftVar.ofOpt) τs).substSymbolicIds ρ)
      (τ.substDecl T_d (αs.map LftVar.ofOpt) (τs.map (Ty.substSymbolicIds ρ))) := by
  suffices key : ∀ τ : Ty, ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (τs : List Ty),
      SubstWfOk D T_d Δ τs (τs.map (Ty.substSymbolicIds ρ)) →
      τ.WellFormedL D T_d.boundTyVarCtx → τ.Closed → τ.symbolicIds = ∅ →
      LayoutEquivalent D ((τ.substDecl T_d (αs.map LftVar.ofOpt) τs).substSymbolicIds ρ)
        (τ.substDecl T_d (αs.map LftVar.ofOpt) (τs.map (Ty.substSymbolicIds ρ))) from
    key τ T_d αs τs hok hw hc hs
  intro τ
  refine Ty.induct_open (motive := fun τ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (τs : List Ty),
      SubstWfOk D T_d Δ τs (τs.map (Ty.substSymbolicIds ρ)) →
      τ.WellFormedL D T_d.boundTyVarCtx → τ.Closed → τ.symbolicIds = ∅ →
      LayoutEquivalent D ((τ.substDecl T_d (αs.map LftVar.ofOpt) τs).substSymbolicIds ρ)
        (τ.substDecl T_d (αs.map LftVar.ofOpt) (τs.map (Ty.substSymbolicIds ρ))))
    ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan ?box ?tuple ?adt
    ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants τ
  case lit =>
    intro l T_d αs τs hok hw hc hs
    simp only [Ty.substDecl, Ty.substSymbolicIds]
    exact .refl rfl
  case var =>
    intro a T_d αs τs hok hw hc hs
    simp only [Ty.substDecl, tyArg_substSymbolicIds]
    exact .refl rfl
  case symbolic =>
    intro s l T_d αs τs hok hw hc hs
    simp [Ty.symbolicIds] at hs
  case tuple =>
    intro vs ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Ty.symbolicIds] at hs
    simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
    simp only [Ty.substDecl, Ty.substSymbolicIds]
    refine .tuple rfl rfl (by simp) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih vs[i] (List.getElem_mem hi) _ _ _ hok (hw _ (List.getElem_mem hi))
        (hc _ (List.getElem_mem hi)) (symbolicIds_empty_of_mem hs (List.getElem_mem hi))
  case mutBorrow =>
    intro α p c ihp ihc T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Ty.symbolicIds, Finset.union_eq_empty] at hs
    simp only [Ty.Closed, Ty.ClosedIn] at hc
    simp only [Ty.substDecl, Ty.substSymbolicIds]
    exact .mutBorrow rfl rfl (ihp _ _ _ hok hw.2.1 hc.2.1 hs.1) (ihc _ _ _ hok hw.2.2 hc.2.2 hs.2)
  case shrBorrow =>
    intro α v ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Ty.symbolicIds] at hs
    simp only [Ty.Closed, Ty.ClosedIn] at hc
    simp only [Ty.substDecl, Ty.substSymbolicIds]
    exact .shrBorrow rfl rfl (ih _ _ _ hok hw hc.2 hs)
  case mutLoan =>
    intro α v ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Ty.symbolicIds] at hs
    simp only [Ty.Closed, Ty.ClosedIn] at hc
    simp only [Ty.substDecl, Ty.substSymbolicIds]
    exact .mutLoan rfl rfl (ih _ _ _ hok hw hc.2 hs)
  case shrLoan =>
    intro α v ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Ty.symbolicIds] at hs
    simp only [Ty.Closed, Ty.ClosedIn] at hc
    simp only [Ty.substDecl, Ty.substSymbolicIds]
    exact .shrLoan rfl rfl (ih _ _ _ hok hw hc.2 hs)
  case resBorrow =>
    intro α p β f ihp ihf T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Ty.symbolicIds, Finset.union_eq_empty] at hs
    simp only [Ty.Closed, Ty.ClosedIn] at hc
    simp only [Ty.substDecl, Ty.substSymbolicIds]
    exact .resBorrow rfl rfl (ihp _ _ _ hok hw.2.1 hc.2.1 hs.1)
      (ihf _ _ _ hok hw.2.2 hc.2.2.2 hs.2)
  case resLoan =>
    intro α p c β f ihp ihc ihf T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Ty.symbolicIds, Finset.union_eq_empty] at hs
    simp only [Ty.Closed, Ty.ClosedIn] at hc
    simp only [Ty.substDecl, Ty.substSymbolicIds]
    exact .resLoan rfl rfl (ihp _ _ _ hok hw.2.2.1 hc.2.1 hs.1.1)
      (ihc _ _ _ hok hw.2.2.2.1 hc.2.2.1 hs.1.2) (ihf _ _ _ hok hw.2.2.2.2 hc.2.2.2.2 hs.2)
  case box =>
    intro v ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Ty.symbolicIds] at hs
    simp only [Ty.Closed, Ty.ClosedIn] at hc
    simp only [Ty.substDecl, Ty.substSymbolicIds]
    exact .box rfl rfl (ih _ _ _ hok hw hc hs)
  case adt =>
    intro T βs vs ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Ty.symbolicIds] at hs
    simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
    obtain ⟨⟨U_d, hd, hα, hτ⟩, hw⟩ := hw
    simp only [Ty.substDecl, Ty.substSymbolicIds]
    refine .adt rfl rfl hd (by simp) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih vs[i] (List.getElem_mem hi) _ _ _ hok (hw _ (List.getElem_mem hi))
        (hc.2 _ (List.getElem_mem hi)) (symbolicIds_empty_of_mem hs (List.getElem_mem hi))
  case cons =>
    intro T n vs ws ihv ihw T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Ty.symbolicIds] at hs
    simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
    simp only [Ty.substDecl, Ty.substSymbolicIds]
    refine .cons rfl rfl (by simp) ?_ (by simp) ?_
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact hok.compat (hw.1 _ (List.getElem_mem hi)) (hc.1 _ (List.getElem_mem hi))
    · intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ihw ws[i] (List.getElem_mem hi) _ _ _ hok (hw.2.2 _ (List.getElem_mem hi))
          (hc.2 _ (List.getElem_mem hi)) (symbolicIds_empty_of_mem hs (List.getElem_mem hi))
  case bot =>
    intro v ih T_d αs τs hok hw hc hs
    unfold_wfr hw
    simp only [Ty.Closed, Ty.ClosedIn] at hc
    simp only [Ty.substDecl, Ty.substSymbolicIds]
    exact .bot rfl rfl (hok.compat hw hc)
  case fnPtr =>
    intro n C vs w _ _ ihopen T_d αs τs hok hw hc hs
    obtain ⟨ηs, hlenη, hnd, hfr⟩ := Lifetime.exists_fresh_list
      (T_d.boundLifetimes ∪ (Ty.fnPtr n C vs w).fullLifetimes ∪
        (((Ty.fnPtr n C vs w).substDecl T_d (αs.map LftVar.ofOpt) τs).substSymbolicIds
          ρ).fullLifetimes ∪
        ((Ty.fnPtr n C vs w).substDecl T_d (αs.map LftVar.ofOpt)
          (τs.map (Ty.substSymbolicIds ρ))).fullLifetimes) n
    have hT : ∀ β ∈ ηs, β ∉ T_d.boundLifetimes := fun β hβ hm =>
      hfr β hβ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
    have hcomp : ∀ x, (x ∈ vs ∨ x = w) → ∀ β ∈ ηs, β ∉ x.fullLifetimes := by
      intro x hx β hβ hm
      refine hfr β hβ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ ?_)))
      simp only [Ty.fullLifetimes, Finset.mem_union]
      rcases hx with hx | rfl
      · exact Or.inl (Or.inr (Tys.mem_foldl_fullLifetimes hx hm))
      · exact Or.inr hm
    have hβs : (ηs.map some).length = n := by simpa using hlenη
    have hwo := Ty.WellFormedL.fnPtr_open hok.decls hw hc (ηs.map some) hβs
    have hcl := hc
    simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hcl
    have hok' : SubstWfOk D (T_d.extendLfts ηs) Δ τs (τs.map (Ty.substSymbolicIds ρ)) :=
      ⟨hok.decls, hok.len, hok.len', hok.args, hok.args', hok.shape, hok.closed, hok.closed'⟩
    have hso : ∀ x, (x ∈ vs ∨ x = w) → (x.open (ηs.map some)).symbolicIds = ∅ := by
      intro x hx
      rw [Ty.symbolicIds_openLft]
      rcases hx with hx | rfl
      · simp only [Ty.symbolicIds] at hs
        exact symbolicIds_empty_of_mem (Finset.union_eq_empty.mp hs).1 hx
      · simp only [Ty.symbolicIds] at hs
        exact (Finset.union_eq_empty.mp hs).2
    have hfr' := hfr
    simp only [Ty.substDecl, Ty.substSymbolicIds] at hfr'
    simp only [Ty.substDecl, Ty.substSymbolicIds]
    refine Ty.LayoutEquivalent.fnPtr_fresh (by simp) ηs hlenη hnd
      (fun a ha hm => ?_) (fun i hi => ?_) ?_
    · rcases Finset.mem_union.mp hm with hm | hm
      · exact hfr' a ha (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      · exact hfr' a ha (Finset.mem_union_right _ hm)
    · have hi' : i < vs.length := by simpa using hi
      have hm := List.getElem_mem hi'
      simp only [List.getElem_map]
      rw [← Ty.substSymbolicIds_openBody,
        Ty.substDecl_openBody_fresh hT (hcomp _ (Or.inl hm)) αs hok.closed,
        Ty.substDecl_openBody_fresh hT (hcomp _ (Or.inl hm)) αs hok.closed']
      exact (ihopen 0 (ηs.map some)).1 _ hm (T_d.extendLfts ηs) (T_d.padArgs αs ηs) τs hok'
        (hwo.2.1 _ hm) (Ty.LC_openBody hβs (hcl.2.1 _ hm)) (hso _ (Or.inl hm))
    · rw [← Ty.substSymbolicIds_openBody,
        Ty.substDecl_openBody_fresh hT (hcomp _ (Or.inr rfl)) αs hok.closed,
        Ty.substDecl_openBody_fresh hT (hcomp _ (Or.inr rfl)) αs hok.closed']
      exact (ihopen 0 (ηs.map some)).2 (T_d.extendLfts ηs) (T_d.padArgs αs ηs) τs hok'
        hwo.2.2 (Ty.LC_openBody hβs hcl.2.2) (hso _ (Or.inr rfl))
  case ifThenElse =>
    intro s v w ihv ihw T_d αs τs hok hw hc hs
    simp [Ty.symbolicIds] at hs
  case variants =>
    intro T vs V _ ihV T_d αs τs hok hw hc hs
    obtain ⟨hwv, -, hwV⟩ := Ty.WellFormedL.variants_iff.mp hw
    have hc' : Tys.ClosedIn [] vs ∧ Variants.ClosedIn [] V := hc
    rw [Ty.substDecl_variants, Ty.substSymbolicIds_variants, Ty.substDecl_variants,
      Variants.map_optMap_map]
    refine .variants rfl rfl (by simp) (fun i hi => ?_) (by simp) (fun n => ?_)
      (fun n υs υs' h h' => ?_) (fun n υs υs' h h' k hk hk' => ?_)
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact hok.compat (hwv _ (List.getElem_mem hi)) (Tys.LC_iff.mp hc'.1 _ (List.getElem_mem hi))
    · simp only [Variants.lookup_map_optMap_eq_none]
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      obtain ⟨υs₁, h₁, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h'
      obtain rfl := Option.some.inj (h₀.symm.trans h₁)
      simp
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      obtain ⟨υs₁, h₁, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h'
      obtain rfl := Option.some.inj (h₀.symm.trans h₁)
      simp only [List.length_map] at hk
      simp only [List.getElem_map, Function.comp_apply]
      have hm := List.getElem_mem hk
      refine ihV υs₀ (Variants.lookup_mem h₀) _ hm _ _ _ hok
        (hwV υs₀ (Variants.lookup_mem h₀) _ hm)
        (Variants.LC_iff.mp hc'.2 υs₀ (Variants.lookup_mem h₀) _ hm) ?_
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      exact (Finset.eq_empty_iff_forall_notMem.mp hs) x
        (Ty.mem_symbolicIds_variants.mpr ⟨υs₀, Variants.lookup_mem h₀, _, hm, hx⟩)

theorem TypeDecl.fieldTypes_substSymbolicIds_layoutEquivalent
    {D : DeclCtx} {T : String} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Ty} {n : Nat}
    (ρ : SymbolicId → SymbolicId)
    (hok : SubstWfOk D T_d Δ τs (τs.map (Ty.substSymbolicIds ρ)))
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length) :
    Ty.LayoutEquivalent D ((T_d.fieldTypes n αs τs)[k].substSymbolicIds ρ)
      ((T_d.fieldTypes n αs (τs.map (Ty.substSymbolicIds ρ)))[k]'(by
        simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk)) := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hk' : k < (T_d.ctor n).types.length := by
    simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk
  obtain ⟨hconsistent, hctors, -⟩ := hok.decls.typeDecl hd
  have hw := hctors.types hctor k hk'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hs⟩ := hconsistent
  have hs' := hs _ hctor _ (List.getElem_mem hk')
  simpa only [TypeDecl.fieldTypes_eq_substDecl, List.getElem_map] using
    Ty.substDecl_substSymbolicIds_layoutEquivalent ρ hok hw.toLayoutBound.toL hw.closed hs'

theorem Ty.LCv_substSymbolicIds' (σ : SymbolicId → SymbolicId) (τ : Ty) :
    ∀ (A : List Nat), τ.LCv A → (τ.substSymbolicIds σ).LCv A := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (A : List Nat), τ.LCv A → (τ.substSymbolicIds σ).LCv A)
    (motive_2 := fun τs => ∀ (A : List Nat), Tys.LCv A τs →
      Tys.LCv A (τs.map (Ty.substSymbolicIds σ)))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ (A : List Nat), Tys.LCv A υs →
      Tys.LCv A (υs.map (Ty.substSymbolicIds σ)))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ (A : List Nat), Tys.LCv A υs →
      Tys.LCv A (υs.map (Ty.substSymbolicIds σ)))
    (t := τ)
  case lit | var | symbolic | bot => intros; simp only [Ty.substSymbolicIds, Ty.LCv]
  case tuple =>
    intro τs ih A h
    simp only [Ty.substSymbolicIds, Ty.LCv] at h ⊢
    exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Ty.substSymbolicIds, Ty.LCv] at h ⊢
    exact ⟨h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A h
    simp only [Ty.substSymbolicIds, Ty.LCv] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case box =>
    intro τ ih A h
    simp only [Ty.substSymbolicIds, Ty.LCv] at h ⊢
    exact ih A h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Ty.substSymbolicIds, Ty.LCv] at h ⊢
    exact ⟨h.1, ihp A h.2.1, h.2.2.1, ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Ty.substSymbolicIds, Ty.LCv] at h ⊢
    exact ⟨h.1, ihp A h.2.1, ihq A h.2.2.1, h.2.2.2.1, ihf A h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A h
    simp only [Ty.substSymbolicIds, Ty.LCv] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case cons =>
    intro T m τs υs _ ihυ A h
    simp only [Ty.substSymbolicIds, Ty.LCv] at h ⊢
    exact ihυ A h
  case fnPtr =>
    intro m C τs τ ihs ih A h
    simp only [Ty.substSymbolicIds, Ty.LCv] at h ⊢
    exact ⟨h.1, ihs (m :: A) h.2.1, ih (m :: A) h.2.2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A h
    simp only [Ty.substSymbolicIds, Ty.LCv] at h ⊢
    exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  case variants =>
    intro T τs V _ ihV A h
    rw [Ty.substSymbolicIds_variants]
    simp only [Ty.LCv, Variants.LCv_iff] at h ⊢
    intro υs' hυs' υ' hυ'
    obtain ⟨υs, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
    obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
    exact Tys.LCv_iff.mp (ihV υs h₀ A (Tys.LCv_iff.mpr (h υs h₀))) _ (List.mem_map_of_mem hυ)
  case nil => intros; trivial
  case cons => intro τ τs ih ihs A h; exact ⟨ih A h.1, ihs A h.2⟩
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

theorem Ty.LCv.substSymbolicIds (σ : SymbolicId → SymbolicId) {τ : Ty}
    (h : τ.LCv A) : (τ.substSymbolicIds σ).LCv A :=
  Ty.LCv_substSymbolicIds' σ τ A h

/-- Eliminating an induction hypothesis of a split recursor at a mode index that is not a
    constructor, into a statement indexed by the mode. -/
private theorem SubtypeMode.casesOn_elimSym {Q : SubtypeMode → Prop} {M : SubtypeMode}
    {x : Q M} {pr : Q .regular → Prop} {ps : Q .shared → Prop} {pf : Q .fnptr → Prop}
    {R : SubtypeMode → Prop}
    (h : SubtypeMode.casesOn (motive := fun a => Q a → Prop) M pr ps pf x)
    (hr : ∀ x, pr x → R .regular) (hs : ∀ x, ps x → R .shared)
    (hf : ∀ x, pf x → R .fnptr) : R M := by
  cases M with
  | regular => exact hr x h
  | shared => exact hs x h
  | fnptr => exact hf x h

section NamespaceTransport

variable {D : DeclCtx} {ρ : SymbolicId → SymbolicId}
  (hD : D.WellFormed)
  (hρ : ∀ {Δ : TyVarCtx} {τ : Ty},
    τ.WellFormedL D Δ → τ.LCv [] → Compat D τ (τ.substSymbolicIds ρ))

include hD hρ

private theorem namespace_wellFormedL {Δ : TyVarCtx} {τ : Ty}
    (hw : τ.WellFormedL D Δ) (hc : τ.Closed) : (τ.substSymbolicIds ρ).WellFormedL D Δ :=
  (Compat.wellFormedL_iff hD (hρ hw (Ty.ClosedIn.toLCv hc)) hc).mp hw

omit hD in
private theorem namespace_compat {Δ : TyVarCtx} {v w : Ty}
    (hv : v.WellFormedL D Δ) (hw : w.WellFormedL D Δ)
    (hc : Compat D v w)
    (hlv : v.LCv [] := by lcv_close) (hlw : w.LCv [] := by lcv_close) : Compat D (v.substSymbolicIds ρ) (w.substSymbolicIds ρ) :=
  (hρ hv hlv).symm.trans (hc.trans (hρ hw hlw))

private theorem namespace_substWfOk {Δ : TyVarCtx} {T_d : TypeDecl}
    {τs : List Ty} (hlen : T_d.typeVars.length = τs.length)
    (hw : ∀ τ ∈ τs, τ.WellFormedL D Δ) (hc : ∀ τ ∈ τs, τ.Closed) :
    SubstWfOk D T_d Δ τs (τs.map (Ty.substSymbolicIds ρ)) := by
  refine ⟨hD, hlen, by simpa using hlen, hw, ?_, ?_, hc, ?_⟩
  · intro τ hτ
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
    exact namespace_wellFormedL hD hρ (hw v hv) (hc v hv)
  · rw [List.map_map]
    apply List.map_congr_left
    intro v hv
    exact (hρ (hw v hv) (Ty.ClosedIn.toLCv (hc v hv))).toShape
  · intro τ hτ
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
    exact Ty.closedIn_substSymbolicIds ρ v [] (hc v hv)


private theorem namespace_field_subtypes {Δ : TyVarCtx} {T : String}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl T T_d) (hlc : (Ty.adt T (αs.map LftVar.ofOpt) τs).ClosedIn [])
    (hwr : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    {n : Nat} (hn : n < T_d.constructors.length)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (Γ : LftCtx) (Α : LftSet) (m : SubtypeMode := .regular) :
    let v := (T_d.fieldTypes n αs τs)[k].substSymbolicIds ρ
    let w := (T_d.fieldTypes n αs (τs.map (Ty.substSymbolicIds ρ)))[k]'(by
      simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk)
    SubtypeM D Δ Γ Α m v w ∧ SubtypeM D Δ Γ Α m w v := by
  have hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormedLayout D Δ := hwr.toLayout hlc
  obtain ⟨⟨U_d, hu, hlenα, hlenτ⟩, hargs, -⟩ := Ty.WellFormedLayout.adt_iff.mp hw
  have heq := hd.unique hu
  subst U_d
  have hok := namespace_substWfOk hD hρ hlenτ (fun v hv => (hargs v hv).toL)
    (fun v hv => (hargs v hv).closed _)
  have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd hw k hk
  have hw' : (Ty.adt T (αs.map LftVar.ofOpt) (τs.map (Ty.substSymbolicIds ρ))).WellFormedL D Δ :=
    Ty.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, hlenα, hok.len'⟩, hok.args'⟩
  have hk' : k < (T_d.fieldTypes n αs (τs.map (Ty.substSymbolicIds ρ))).length := by
    simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hk
  have hcl' : Tys.ClosedIn [] (τs.map (Ty.substSymbolicIds ρ)) := Tys.LC_iff.mpr hok.closed'
  have hfield' := TypeDecl.fieldTypes_wellFormedL hD hd hw' k hk' hcl'
  have hv := hfield.substSymbolicIds ρ
  exact (TypeDecl.fieldTypes_substSymbolicIds_layoutEquivalent ρ hok hd hn k hk).subtypeRecCS
    hD m Δ Γ Α hv.closed (TypeDecl.fieldTypes_getElem_closed hD hd hcl' k hk') hv.toL hfield'

omit hD hρ in
/-- Namespace substitution commutes with sanitizing. -/
theorem Ty.substSymbolicIds_sanitize (ρ : SymbolicId → SymbolicId) (τ : Ty) :
    ∀ A, (τ.sanitize A).substSymbolicIds ρ = (τ.substSymbolicIds ρ).sanitize A := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ A, (τ.sanitize A).substSymbolicIds ρ = (τ.substSymbolicIds ρ).sanitize A)
    (motive_2 := fun vs => ∀ A, (vs.map (Ty.sanitize A)).map (Ty.substSymbolicIds ρ) =
      (vs.map (Ty.substSymbolicIds ρ)).map (Ty.sanitize A))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ A, (υs.map (Ty.sanitize A)).map
                            (Ty.substSymbolicIds ρ) =
      (υs.map (Ty.substSymbolicIds ρ)).map (Ty.sanitize A))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ A, (υs.map (Ty.sanitize A)).map
                              (Ty.substSymbolicIds ρ) =
      (υs.map (Ty.substSymbolicIds ρ)).map (Ty.sanitize A))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.sanitize, Ty.substSymbolicIds]
  case tuple =>
    intro vs ih A
    simp only [Ty.sanitize, Ty.substSymbolicIds, ih]
  case mutBorrow =>
    intro α p q ihp ihq A
    simp only [Ty.sanitize, Ty.substSymbolicIds, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih A
    simp only [Ty.sanitize, Ty.substSymbolicIds, ih]
  case resBorrow =>
    intro α p β f ihp ihf A
    simp only [Ty.sanitize, Ty.substSymbolicIds, ihp, ihf]
  case resLoan =>
    intro α p q β f ihp ihq ihf A
    simp only [Ty.sanitize, Ty.substSymbolicIds, ihp, ihq, ihf]
  case box =>
    intro v ih A
    simp only [Ty.sanitize, Ty.substSymbolicIds, ih]
  case adt =>
    intro T αs vs ih A
    simp only [Ty.sanitize, Ty.substSymbolicIds, ih]
  case cons =>
    intro T n vs ws ihv ihw A
    simp only [Ty.sanitize, Ty.substSymbolicIds, ihw]
  case bot =>
    intro v ih A
    simp only [Ty.sanitize, Ty.substSymbolicIds]
  case fnPtr =>
    intro n C vs v ihs ih A
    simp only [Ty.sanitize, Ty.substSymbolicIds, ihs, ih]
  case ifThenElse =>
    intro s v w ihv ihw A
    simp only [Ty.sanitize, Ty.substSymbolicIds, ihv, ihw]
  case variants =>
    intro T τs V _ ihV A
    rw [Ty.sanitize_variants, Ty.substSymbolicIds_variants, Ty.substSymbolicIds_variants,
      Ty.sanitize_variants, Variants.map_optMap_comm fun υs h => ihV υs h A]
  case nil => intro A; rfl
  case cons =>
    intro v vs ih ihs A
    simp only [List.map_cons, ih, ihs]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- Proven together: the two judgements are mutually defined. The induction is
    on derivations between locally closed values (`subtypeBlock_closedRec`):
    the bridge between instantiated field types needs local closure. -/
private theorem subtypeBlock_substSymbolicIds {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v w : Ty}, SharedSubtype D Δ Γ v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
      SharedSubtype D Δ Γ ((v.sanitize []).substSymbolicIds ρ) ((w.sanitize []).substSymbolicIds ρ)) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v w : Ty}, Subtype D Δ Γ Α v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
      Subtype D Δ Γ Α ((v.sanitize []).substSymbolicIds ρ)
        ((w.sanitize []).substSymbolicIds ρ)) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v w : Ty}, SubtypeM D Δ Γ Α .fnptr v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
      SubtypeM D Δ Γ Α .fnptr ((v.sanitize []).substSymbolicIds ρ)
        ((w.sanitize []).substSymbolicIds ρ)) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty},
      Forgettable D Δ Γ Α inside v → v.WellFormedL D Δ → v.Closed →
      Forgettable D Δ Γ Α inside
        ((v.sanitize []).substSymbolicIds ρ)) := by
  refine subtypeBlock_closedRecD (Δ := Δ) hD
      (fun Γ v w => SharedSubtype D Δ Γ (v.substSymbolicIds ρ) (w.substSymbolicIds ρ))
      (fun Γ p v w => SharedSubtypeV D Δ Γ p (v.substSymbolicIds ρ) (w.substSymbolicIds ρ))
      (fun Γ Α v w => Subtype D Δ Γ Α (v.substSymbolicIds ρ) (w.substSymbolicIds ρ))
      (fun Γ p v w => SubtypeV D Δ Γ p (v.substSymbolicIds ρ) (w.substSymbolicIds ρ))
      (fun Γ Α v w => SubtypeM D Δ Γ Α .fnptr (v.substSymbolicIds ρ) (w.substSymbolicIds ρ))
      (fun Γ p v w => SubtypeMV D Δ Γ .fnptr p (v.substSymbolicIds ρ) (w.substSymbolicIds ρ))
      (fun Γ Α inside v => Forgettable D Δ Γ Α inside (v.substSymbolicIds ρ))
      (fun _ _ _ _ _ _ _ h₀ h₁ => SubtypeM.trans h₀ h₁)
      (fun _ _ _ _ _ _ _ h₀ h₁ => SubtypeM.trans h₀ h₁)
      (fun _ _ _ _ _ _ _ h₀ h₁ => SubtypeM.trans h₀ h₁)
      ?sRefl ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan ?sResBorrow
      ?sResBorrowActivate ?sResBorrowRight ?sResLoanDeadRight ?sBox ?sTuple ?sMutLoanDeadLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr ?sSymbolicElim
      ?sSymbolicSubtype ?sIfThenElse ?sVariants ?sConsVariants ?sVariantsCons ?sVariantsAdt
      ?sSharedShrLoanLeft ?sSharedBot ?sSharedMutBorrowDeadRight ?sSharedShrBorrowDeadRight
          ?sSharedMutLoanRight
      ?sSharedResLoan ?sSharedResLoanActivate ?sCovariant ?sContravariant ?sInvariant ?refl
      ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow ?resBorrowActivate
      ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple
      ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt
      ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants
      ?consVariants ?variantsCons ?variantsAdt ?covariant
      ?contravariant ?invariant
      ?fnRefl ?fnLiteralValue ?fnMutBorrow ?fnShrBorrow ?fnMutLoan ?fnShrLoan ?fnResBorrow
      ?fnResBorrowRight ?fnResLoan ?fnBox ?fnTuple ?fnBot ?fnMutLoanRight ?fnShrLoanRight ?fnAdt
      ?fnCons ?fnConsAdt ?fnAdtStruct ?fnFnPtr ?fnIfThenElse ?fnVariants ?fnConsVariants
      ?fnVariantsCons ?fnVariantsAdt ?fnCovariant ?fnContravariant
      ?fnInvariant
      ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan
      ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr ?fSymbolic
      ?fIfThenElse ?fVariants
  case sVariants =>
    intro Γ Α v w T T_d τs τs' V V' σ he₀ he₁ hd hlenτ harity hargs hV hV' hnone hlenυ _ hσ
      hlen'
      hcomp ih hw hw' hc hc'
    subst he₀ he₁ hσ
    rw [Ty.substSymbolicIds_variants, Ty.substSymbolicIds_variants]
    refine .variants rfl rfl hd hlenτ harity hargs (by simpa using hV) (by simpa using hV')
      (fun n hn => ?_) (fun n υs υs' h => ?_)
          (fun n υs υs' h k hk hk' => ?_) rfl
      (fun n υs' h => ?_) (fun n υs' h k hk hk' => ?_)
    · rw [Ne, Variants.lookup_map_optMap_eq_none] at hn ⊢
      exact hnone n hn
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      simpa using hlenυ n υs₀ υs₀' ⟨h₀, h₀'⟩
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      rw [List.length_map] at hk hk'
      simp only [List.getElem_map]
      exact ih n υs₀ υs₀' ⟨h₀, h₀'⟩ k hk hk' (Ty.WellFormedL.variants_field hw h₀ hk)
        (Ty.WellFormedL.variants_field hw' h₀' hk') (Ty.Closed.variants_field hc h₀ hk)
        (Ty.Closed.variants_field hc' h₀' hk')
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      simpa using hlen' n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      rw [List.length_map] at hk
      simp only [List.getElem_map]
      exact (hcomp n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩ k hk hk').trans
        (hρ (Ty.WellFormedL.variants_field hw' h₀' hk)
          (Ty.ClosedIn.toLCvIn _ [] (Ty.Closed.variants_field hc' h₀' hk)))
  case sConsVariants =>
    intro Γ Α v w T T_d n τs υs V he₀ he₁ hd hV hn hnone _ _ _ _
    subst he₀ he₁
    rw [Ty.substSymbolicIds_variants]
    simp only [Ty.substSymbolicIds]
    refine .consVariants rfl rfl hd (by simpa using hV) ?_ (fun n' hn' => ?_)
    · rw [Variants.lookup_map_optMap, hn]
      rfl
    · rw [Variants.lookup_map_optMap, hnone n' hn']
      rfl
  case sVariantsCons =>
    intro Γ Α v w T T_d n τs τs' υs υs' V he₀ he₁ hd hV hlenτ hargs hn hnone hlenυ _ ih hw hw' hc
      hc'
    subst he₀ he₁
    rw [Ty.substSymbolicIds_variants]
    simp only [Ty.substSymbolicIds]
    refine .variantsCons rfl rfl hd (by simpa using hV) hlenτ hargs
      ((Variants.lookup_map_optMap _ V n).trans (congrArg (Option.map (List.map _)) hn))
      (fun n' hn' => ?_) (by simpa using hlenυ) (fun k hk => ?_)
    · rw [Variants.lookup_map_optMap, hnone n' hn']
      rfl
    · simp only [List.length_map] at hk
      simpa only [List.getElem_map] using
        ih k hk (Ty.WellFormedL.variants_field hw hn hk)
          ((Ty.WellFormedL.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
          (Ty.Closed.variants_field hc hn hk) (by lcv_close)
  case sVariantsAdt =>
    intro Γ Α v w T T_d αs' τs τs' V σ he₀ he₁ hd hα hlenτ harity hargs hV hex hσ hlen _ ih hw hw'
      hc hc'
    subst he₀ he₁ hσ
    have hargs' := (Ty.WellFormedL.adt_iff.mp hw').2
    rw [Ty.substSymbolicIds_variants]
    simp only [Ty.substSymbolicIds]
    refine .variantsAdt rfl rfl hd hα (by simpa using hlenτ) (by simpa using harity)
      (fun j hj => ?_) (by simpa using hV) (fun n υs h => ?_)
      rfl (fun n υs h => ?_) (fun n υs h k hk hk' => ?_)
    · simp only [List.getElem_map]
      exact (hargs j hj).trans (hρ (hargs' _ (List.getElem_mem (by omega))) (by lcv_close))
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      exact hex n υs₀ h₀
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      simpa using hlen n υs₀ h₀
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      rw [List.length_map] at hk
      have hn := Ty.WellFormedL.variants_lt_ctors hw hd h₀
      have hkf : k < (T_d.fieldTypes n αs' τs').length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
      have hkg : k < (T_d.fieldTypes n αs' (τs'.map (Ty.substSymbolicIds ρ))).length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw'.toLayout hc') k hkf
      have hren := ih n υs₀ h₀ k hk hk' (Ty.WellFormedL.variants_field hw h₀ hk)
        (TypeDecl.getElem_fieldTypes hkf hk' ▸ hfield.toL) (Ty.Closed.variants_field hc h₀ hk)
        (TypeDecl.getElem_fieldTypes hkf hk' ▸ hfield.closed)
      rw [← TypeDecl.getElem_fieldTypes hkf hk'] at hren
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw' hn k hkf Γ ∅ .shared).1
      simp only [List.getElem_map]
      rw [← TypeDecl.getElem_fieldTypes hkg hk']
      exact SubtypeM.trans hren hbridge
  case variants =>
    intro Γ Α v w T T_d τs τs' V V' σ he₀ he₁ hd hlenτ harity hargs hV hV' hnone hlenυ _ hσ
      hlen'
      hcomp ih hw hw' hc hc'
    subst he₀ he₁ hσ
    rw [Ty.substSymbolicIds_variants, Ty.substSymbolicIds_variants]
    refine .variants rfl rfl hd hlenτ harity hargs (by simpa using hV) (by simpa using hV')
      (fun n hn => ?_) (fun n υs υs' h => ?_)
          (fun n υs υs' h k hk hk' => ?_) rfl
      (fun n υs' h => ?_) (fun n υs' h k hk hk' => ?_)
    · rw [Ne, Variants.lookup_map_optMap_eq_none] at hn ⊢
      exact hnone n hn
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      simpa using hlenυ n υs₀ υs₀' ⟨h₀, h₀'⟩
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      rw [List.length_map] at hk hk'
      simp only [List.getElem_map]
      exact ih n υs₀ υs₀' ⟨h₀, h₀'⟩ k hk hk' (Ty.WellFormedL.variants_field hw h₀ hk)
        (Ty.WellFormedL.variants_field hw' h₀' hk') (Ty.Closed.variants_field hc h₀ hk)
        (Ty.Closed.variants_field hc' h₀' hk')
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      simpa using hlen' n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      rw [List.length_map] at hk
      simp only [List.getElem_map]
      exact (hcomp n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩ k hk hk').trans
        (hρ (Ty.WellFormedL.variants_field hw' h₀' hk)
          (Ty.ClosedIn.toLCvIn _ [] (Ty.Closed.variants_field hc' h₀' hk)))
  case consVariants =>
    intro Γ Α v w T T_d n τs υs V he₀ he₁ hd hV hn hnone _ _ _ _
    subst he₀ he₁
    rw [Ty.substSymbolicIds_variants]
    simp only [Ty.substSymbolicIds]
    refine .consVariants rfl rfl hd (by simpa using hV) ?_ (fun n' hn' => ?_)
    · rw [Variants.lookup_map_optMap, hn]
      rfl
    · rw [Variants.lookup_map_optMap, hnone n' hn']
      rfl
  case variantsCons =>
    intro Γ Α v w T T_d n τs τs' υs υs' V he₀ he₁ hd hV hlenτ hargs hn hnone hlenυ _ ih hw hw' hc
      hc'
    subst he₀ he₁
    rw [Ty.substSymbolicIds_variants]
    simp only [Ty.substSymbolicIds]
    refine .variantsCons rfl rfl hd (by simpa using hV) hlenτ hargs
      ((Variants.lookup_map_optMap _ V n).trans (congrArg (Option.map (List.map _)) hn))
      (fun n' hn' => ?_) (by simpa using hlenυ) (fun k hk => ?_)
    · rw [Variants.lookup_map_optMap, hnone n' hn']
      rfl
    · simp only [List.length_map] at hk
      simpa only [List.getElem_map] using
        ih k hk (Ty.WellFormedL.variants_field hw hn hk)
          ((Ty.WellFormedL.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
          (Ty.Closed.variants_field hc hn hk) (by lcv_close)
  case variantsAdt =>
    intro Γ Α v w T T_d αs' τs τs' V σ he₀ he₁ hd hα hlenτ harity hargs hV hex hσ hlen _ ih hw hw'
      hc hc'
    subst he₀ he₁ hσ
    have hargs' := (Ty.WellFormedL.adt_iff.mp hw').2
    rw [Ty.substSymbolicIds_variants]
    simp only [Ty.substSymbolicIds]
    refine .variantsAdt rfl rfl hd hα (by simpa using hlenτ) (by simpa using harity)
      (fun j hj => ?_) (by simpa using hV) (fun n υs h => ?_)
      rfl (fun n υs h => ?_) (fun n υs h k hk hk' => ?_)
    · simp only [List.getElem_map]
      exact (hargs j hj).trans (hρ (hargs' _ (List.getElem_mem (by omega))) (by lcv_close))
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      exact hex n υs₀ h₀
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      simpa using hlen n υs₀ h₀
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      rw [List.length_map] at hk
      have hn := Ty.WellFormedL.variants_lt_ctors hw hd h₀
      have hkf : k < (T_d.fieldTypes n αs' τs').length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
      have hkg : k < (T_d.fieldTypes n αs' (τs'.map (Ty.substSymbolicIds ρ))).length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw'.toLayout hc') k hkf
      have hren := ih n υs₀ h₀ k hk hk' (Ty.WellFormedL.variants_field hw h₀ hk)
        (TypeDecl.getElem_fieldTypes hkf hk' ▸ hfield.toL) (Ty.Closed.variants_field hc h₀ hk)
        (TypeDecl.getElem_fieldTypes hkf hk' ▸ hfield.closed)
      rw [← TypeDecl.getElem_fieldTypes hkf hk'] at hren
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw' hn k hkf Γ Α .regular).1
      simp only [List.getElem_map]
      rw [← TypeDecl.getElem_fieldTypes hkg hk']
      exact SubtypeM.trans hren hbridge
  case fnVariants =>
    intro Γ Α v w T T_d τs τs' V V' σ he₀ he₁ hd hlenτ harity hargs hV hV' hnone hlenυ _ hσ
      hlen'
      hcomp ih hw hw' hc hc'
    subst he₀ he₁ hσ
    rw [Ty.substSymbolicIds_variants, Ty.substSymbolicIds_variants]
    refine .variants rfl rfl hd hlenτ harity hargs (by simpa using hV) (by simpa using hV')
      (fun n hn => ?_) (fun n υs υs' h => ?_)
          (fun n υs υs' h k hk hk' => ?_) rfl
      (fun n υs' h => ?_) (fun n υs' h k hk hk' => ?_)
    · rw [Ne, Variants.lookup_map_optMap_eq_none] at hn ⊢
      exact hnone n hn
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      simpa using hlenυ n υs₀ υs₀' ⟨h₀, h₀'⟩
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      rw [List.length_map] at hk hk'
      simp only [List.getElem_map]
      exact ih n υs₀ υs₀' ⟨h₀, h₀'⟩ k hk hk' (Ty.WellFormedL.variants_field hw h₀ hk)
        (Ty.WellFormedL.variants_field hw' h₀' hk') (Ty.Closed.variants_field hc h₀ hk)
        (Ty.Closed.variants_field hc' h₀' hk')
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      simpa using hlen' n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      rw [List.length_map] at hk
      simp only [List.getElem_map]
      exact (hcomp n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩ k hk hk').trans
        (hρ (Ty.WellFormedL.variants_field hw' h₀' hk)
          (Ty.ClosedIn.toLCvIn _ [] (Ty.Closed.variants_field hc' h₀' hk)))
  case fnConsVariants =>
    intro Γ Α v w T T_d n τs υs V he₀ he₁ hd hV hn hnone _ _ _ _
    subst he₀ he₁
    rw [Ty.substSymbolicIds_variants]
    simp only [Ty.substSymbolicIds]
    refine .consVariants rfl rfl hd (by simpa using hV) ?_ (fun n' hn' => ?_)
    · rw [Variants.lookup_map_optMap, hn]
      rfl
    · rw [Variants.lookup_map_optMap, hnone n' hn']
      rfl
  case fnVariantsCons =>
    intro Γ Α v w T T_d n τs τs' υs υs' V he₀ he₁ hd hV hlenτ hargs hn hnone hlenυ _ ih hw hw' hc
      hc'
    subst he₀ he₁
    rw [Ty.substSymbolicIds_variants]
    simp only [Ty.substSymbolicIds]
    refine .variantsCons rfl rfl hd (by simpa using hV) hlenτ hargs
      ((Variants.lookup_map_optMap _ V n).trans (congrArg (Option.map (List.map _)) hn))
      (fun n' hn' => ?_) (by simpa using hlenυ) (fun k hk => ?_)
    · rw [Variants.lookup_map_optMap, hnone n' hn']
      rfl
    · simp only [List.length_map] at hk
      simpa only [List.getElem_map] using
        ih k hk (Ty.WellFormedL.variants_field hw hn hk)
          ((Ty.WellFormedL.cons_iff.mp hw').2.2 _ (List.getElem_mem (by omega)))
          (Ty.Closed.variants_field hc hn hk) (by lcv_close)
  case fnVariantsAdt =>
    intro Γ Α v w T T_d αs' τs τs' V σ he₀ he₁ hd hα hlenτ harity hargs hV hex hσ hlen _ ih hw hw'
      hc hc'
    subst he₀ he₁ hσ
    have hargs' := (Ty.WellFormedL.adt_iff.mp hw').2
    rw [Ty.substSymbolicIds_variants]
    simp only [Ty.substSymbolicIds]
    refine .variantsAdt rfl rfl hd hα (by simpa using hlenτ) (by simpa using harity)
      (fun j hj => ?_) (by simpa using hV) (fun n υs h => ?_)
      rfl (fun n υs h => ?_) (fun n υs h k hk hk' => ?_)
    · simp only [List.getElem_map]
      exact (hargs j hj).trans (hρ (hargs' _ (List.getElem_mem (by omega))) (by lcv_close))
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      exact hex n υs₀ h₀
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      simpa using hlen n υs₀ h₀
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      rw [List.length_map] at hk
      have hn := Ty.WellFormedL.variants_lt_ctors hw hd h₀
      have hkf : k < (T_d.fieldTypes n αs' τs').length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
      have hkg : k < (T_d.fieldTypes n αs' (τs'.map (Ty.substSymbolicIds ρ))).length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw'.toLayout hc') k hkf
      have hren := ih n υs₀ h₀ k hk hk' (Ty.WellFormedL.variants_field hw h₀ hk)
        (TypeDecl.getElem_fieldTypes hkf hk' ▸ hfield.toL) (Ty.Closed.variants_field hc h₀ hk)
        (TypeDecl.getElem_fieldTypes hkf hk' ▸ hfield.closed)
      rw [← TypeDecl.getElem_fieldTypes hkf hk'] at hren
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw' hn k hkf Γ Α .fnptr).1
      simp only [List.getElem_map]
      rw [← TypeDecl.getElem_fieldTypes hkg hk']
      exact SubtypeM.trans hren hbridge
  case fVariants =>
    intro Γ Α inside v T T_d τs V he hd hτ hV hlen _ ih hw hc
    subst he
    rw [Ty.substSymbolicIds_variants]
    refine .variants rfl hd hτ (by simpa using hV) (fun n υs h => ?_) (fun n υs h k hk => ?_)
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      simpa using hlen n υs₀ h₀
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      rw [List.length_map] at hk
      simp only [List.getElem_map]
      exact ih n υs₀ h₀ k hk (Ty.WellFormedL.variants_field hw h₀ hk)
        (Ty.Closed.variants_field hc h₀ hk)
  case sRefl =>
    intro Γ _ v w he hw hw' hc hc'
    subst he
    exact .refl
  case sLiteralValue =>
    intro Γ _ v w lit he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      simp only [Literal.Val.toType, Ty.substSymbolicIds]
      exact .literalValue rfl rfl
    | int τ_int n =>
      simp only [Literal.Val.toType, Ty.substSymbolicIds]
      exact .literalValue rfl rfl
  case sMutBorrow =>
    intro Γ _ v w α β p p' c c' he₀ he₁ hl _ _ ihp ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .mutBorrow rfl rfl hl (ihp hw'.2.1 hw.2.1 hc'.2.1 hc.2.1)
      (ih hw.2.2 hw'.2.2 hc.2.2 hc'.2.2).of_empty_alpha
  case sShrBorrow =>
    intro Γ _ v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .shrBorrow rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case sMutLoan =>
    intro Γ _ v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .mutLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case sShrLoan =>
    intro Γ _ v w α β τ τ' he₀ he₁ _ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact SubtypeM.shrLoan_shared (ih hw hw' hc.2 hc'.2)
  case sResBorrow =>
    intro Γ _ v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ _ _ ih ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .resBorrow rfl rfl hl₀ hl₁ (ih hw.2.1 hw'.2.1 hc.2.1 hc'.2.1).of_empty_alpha
      (ihf hw'.2.2 hw.2.2 hc'.2.2.2 hc.2.2.2)
  case sResBorrowActivate =>
    intro Γ _ v w α β p f he₀ he₁ hd hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Ty.substSymbolicIds]
    exact .resBorrowActivate rfl rfl (by decide) hd
  case sResBorrowRight =>
    intro Γ _ v w α β p f he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Ty.substSymbolicIds]
    exact .resBorrowRight rfl rfl
  case sSharedResLoan =>
    intro Γ _ v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc₀ hf ihc ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .sharedResLoan rfl rfl rfl hl₀ hl₁
      (namespace_compat hρ hw.2.2.1 hw'.2.2.1 hp)
      (ihc hw.2.2.2.1 hw'.2.2.2.1 hc.2.2.1 hc'.2.2.1).of_empty_alpha
      (ihf hw.2.2.2.2 hw'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2)
  case sSharedResLoanActivate =>
    intro Γ _ v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Ty.substSymbolicIds]
    exact .sharedResLoanActivate rfl rfl rfl hd
      (namespace_compat hρ hw.2.2.1 hw.2.2.2.1 hpc)
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 hcf)
  case sResLoanDeadRight =>
    intro Γ _ v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Ty.substSymbolicIds]
    exact .resLoanDeadRight rfl rfl (by decide) hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 hcf)
  case sBox =>
    intro Γ _ v w τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .box rfl rfl (ih hw hw' hc hc')
  case sTuple =>
    intro Γ _ v w vs ws he₀ he₁ hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
    simp only [Ty.substSymbolicIds]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
        (hc _ (List.getElem_mem hi)) (hc' _ (List.getElem_mem (by omega)))
  case sSharedBot =>
    intro Γ _ v w τ τ_p he₀ he₁ hcp hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Ty.substSymbolicIds]
    exact .sharedBotOld rfl rfl rfl ((hρ hw (by lcv_close)).symm.trans hcp)
  case sSharedMutBorrowDeadRight =>
    intro Γ _ v w α τ_0 τ_p τ_c he₀ he₁ hd hcb hw hw' hc hc'
    subst he₀; subst he₁
    have hρw := hρ hw' (by lcv_close)
    simp only [Ty.substSymbolicIds] at hρw ⊢
    exact .sharedMutBorrowDeadRightOld rfl rfl rfl hd ((hρ hw (by lcv_close)).symm.trans (hcb.trans hρw))
  case sSharedShrBorrowDeadRight =>
    intro Γ _ v w α τ_0 τ he₀ he₁ hd hcb hw hw' hc hc'
    subst he₀; subst he₁
    have hρw := hρ hw' (by lcv_close)
    simp only [Ty.substSymbolicIds] at hρw ⊢
    exact .sharedShrBorrowDeadRightOld rfl rfl rfl hd ((hρ hw (by lcv_close)).symm.trans (hcb.trans hρw))
  case sMutLoanDeadLeft =>
    intro Γ _ v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Ty.ClosedIn] at hc
    simp only [Ty.substSymbolicIds]
    exact .mutLoanDeadLeftOld rfl rfl (by decide) hd (ih hw hw' hc.2 hc')
  case sSharedShrLoanLeft =>
    intro Γ _ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Ty.ClosedIn] at hc
    simp only [Ty.substSymbolicIds]
    exact .sharedShrLoanLeftOld rfl rfl rfl (ih hw hw' hc.2 hc')
  case sSharedMutLoanRight =>
    intro Γ _ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Ty.ClosedIn] at hc'
    simp only [Ty.substSymbolicIds]
    exact .sharedMutLoanRightOld rfl rfl rfl (ih hw hw' hc hc'.2)
  case sMutLoanRight =>
    intro Γ _ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Ty.ClosedIn] at hc'
    simp only [Ty.substSymbolicIds]
    exact .mutLoanRightOld rfl rfl (ih hw hw' hc hc'.2)
  case sShrLoanRight =>
    intro Γ _ v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Ty.ClosedIn] at hc'
    simp only [Ty.substSymbolicIds]
    exact .shrLoanRightOld rfl rfl (ih hw hw' hc hc'.2).of_empty_alpha
  case sAdt =>
    intro Γ _ v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
    simp only [Ty.substSymbolicIds]
    refine .adtOld rfl rfl hd hlenα hl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact SubtypeMode.casesOn_elimSym (R := fun a => SubtypeMV D Δ Γ a _ _ _)
      (Q := fun a => SubtypeMV D Δ Γ a (T_d.tyVarVariance i) vs[i] (ws[i]'(by omega)))
      (ih i hi)
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
  case sCons =>
    intro Γ _ v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
    simp only [Ty.substSymbolicIds]
    refine .cons rfl rfl hlent ht (by simpa using hlenv) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi)) (hw'.2.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega)))
  case sConsAdt =>
    intro Γ _ v w T T_d n αs ts us vs fs he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hcar hex
      hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Ty.WellFormedL.adt_iff.mp hw').2
    have hvals := (Ty.WellFormedL.cons_iff.mp hw).2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc
      exact hc.2
    simp only [Ty.substSymbolicIds]
    refine .consAdtOld rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_ (by simpa using hcar) hex
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega))) (by lcv_close))
    · simpa only [List.length_map, TypeDecl.fieldTypes_eq_substDecl] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw'.toLayout hc') i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield.toL
        (hlcv _ (List.getElem_mem hi)) hfield.closed
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw' hn i hk Γ ∅ .shared).1
      have hshared := hbridge
      simpa only [List.getElem_map] using SubtypeM.trans hren hshared
  case sAdtStruct =>
    intro Γ _ v w T T_d αs ts us vs fs he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hcar hex
      hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Ty.WellFormedL.adt_iff.mp hw).2
    have hvals := (Ty.WellFormedL.cons_iff.mp hw').2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc'
      exact hc'.2
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Ty.substSymbolicIds]
    refine .adtStructOld rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_ (by simpa using hcar) hex
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi)) (by lcv_close)).symm.trans (ht i hi)
    · simpa only [List.length_map, TypeDecl.fieldTypes_eq_substDecl] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hi
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw.toLayout hc) i hk
      have hren := ih i hk hfield.toL (hvals _ (List.getElem_mem (by omega))) hfield.closed
        (hlcv _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hc hw hn i hk Γ ∅ .shared).2
      have hfield' := (hbridge.wellFormedL_iff hD).mpr
        (namespace_wellFormedL hD hρ hfield.toL hfield.closed)
      have hshared := hbridge
      simpa only [List.getElem_map] using SubtypeM.trans hshared hren
  case sSymbolicElim =>
    intro Γ _ v w s l he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Ty.substSymbolicIds]
    exact .symbolicElim rfl rfl (by decide)
  case sSymbolicSubtype =>
    intro Γ _ v w s l l' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Ty.substSymbolicIds]
    exact .symbolicSubtype rfl rfl (by decide) (ht.shared_change_alpha ∅)
  case sIfThenElse =>
    intro Γ _ v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1) (ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2)
  case sCovariant =>
    intro Γ v w ht ih hw hw' hc hc'
    exact .covariant (ih hw hw' hc hc')
  case sContravariant =>
    intro Γ v w ht ih hw hw' hc hc'
    exact .contravariant (ih hw' hw hc' hc)
  case sInvariant =>
    intro Γ v w h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    exact .invariant (ih₀ hw hw' hc hc') (ih₁ hw' hw hc' hc)
  case sFnPtr =>
    intro Γ Γ_fb Γ' Γ₃ _ v w γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv₀ hv₁ hlen hfr
      hC'cl hΓ' hδ hΓ₃ hιlen hιlive hCcl hsat hs h ihs ih
      hw hw' hc hc'
    subst hΓ_fb
    unfold Ty.replaceDead at hv₀ hv₁
    have hcm := (Ty.closedIn_mapOptLifetimes_iff (Γ.replaceDead γ) v).mpr hc
    have hcm' := (Ty.closedIn_mapOptLifetimes_iff (Γ.replaceDead γ) w).mpr hc'
    have hwm := (Ty.WellFormedL.mapOptLifetimes_iff hD v (Γ.replaceDead γ) hc).mpr hw
    have hwm' := (Ty.WellFormedL.mapOptLifetimes_iff hD w (Γ.replaceDead γ) hc').mpr hw'
    rw [hv₀] at hcm hwm
    rw [hv₁] at hcm' hwm'
    have hβ : (βs.map some).length = n' := by rw [List.length_map]; exact hfr.1
    have hι : (ιs.map some).length = n := by rw [List.length_map]; exact hιlen
    obtain ⟨-, hwf, hw₀⟩ := (Ty.WellFormedL.fnPtr_iff_at hD ιs hιlen hcm).mp hwm
    obtain ⟨-, hwf', hw₀'⟩ := (Ty.WellFormedL.fnPtr_iff_at hD βs hfr.1 hcm').mp hwm'
    simp only [Ty.ClosedIn, Tys.LC_iff] at hcm hcm'
    refine .fnPtrOld (n := n) (n' := n') (C := C) (C' := C') (τs := τs.map (Ty.substSymbolicIds ρ))
      (τs' := τs'.map (Ty.substSymbolicIds ρ)) (τ := τ.substSymbolicIds ρ) (τ' := τ'.substSymbolicIds ρ)
      ?_ rfl ?_ ?_ (by simpa only [List.length_map] using hlen) ?_ hC'cl hΓ' ?_ hΓ₃ hιlen hιlive
      hCcl hsat ?_ ?_
    · rw [Ty.lifetimes_substSymbolicIds, Ty.lifetimes_substSymbolicIds]
      exact hγ
    · unfold Ty.replaceDead; rw [← Ty.substSymbolicIds_mapOptLifetimes, hv₀]
      simp only [Ty.substSymbolicIds]
    · unfold Ty.replaceDead; rw [← Ty.substSymbolicIds_mapOptLifetimes, hv₁]
      simp only [Ty.substSymbolicIds]
    · rw [Ty.lifetimes_substSymbolicIds, Ty.lifetimes_substSymbolicIds]
      exact hfr
    · rw [Ty.lifetimes_substSymbolicIds, Ty.lifetimes_substSymbolicIds]
      exact hδ
    · intro k hk
      simp only [List.length_map] at hk
      have hk' : k < τs'.length := by omega
      simp only [List.getElem_map, ← Ty.substSymbolicIds_openBody ρ]
      exact ihs k hk (hwf' _ (List.getElem_mem hk')) (hwf _ (List.getElem_mem hk))
        (Ty.LC_openBody hβ (hcm'.2.1 _ (List.getElem_mem hk')))
        (Ty.LC_openBody hι (hcm.2.1 _ (List.getElem_mem hk)))
    · simp only [← Ty.substSymbolicIds_openBody ρ]
      exact ih hw₀ hw₀' (Ty.LC_openBody hι hcm.2.2) (Ty.LC_openBody hβ hcm'.2.2)
  case refl =>
    intro Γ Α v w he hw hw' hc hc'
    subst he
    exact .refl
  case literalValue =>
    intro Γ Α v w lit he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      simp only [Literal.Val.toType, Ty.substSymbolicIds]
      exact .literalValue rfl rfl
    | int τ_int n =>
      simp only [Literal.Val.toType, Ty.substSymbolicIds]
      exact .literalValue rfl rfl
  case mutBorrow =>
    intro Γ Α v w α β p p' c c' he₀ he₁ hl hp hc₀ ihp ihc hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .mutBorrow rfl rfl hl
      (ihp hw'.2.1 hw.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2 hw'.2.2 hc.2.2 hc'.2.2)
  case shrBorrow =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ihs hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .shrBorrow rfl rfl hl (ihs hw hw' hc.2 hc'.2)
  case mutLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .mutLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case shrLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .shrLoanOld rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case resBorrow =>
    intro Γ Α v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .resBorrow rfl rfl hl₀ hl₁
      (ihp hw.2.1 hw'.2.1 hc.2.1 hc'.2.1) (ihf hw'.2.2 hw.2.2 hc'.2.2.2 hc.2.2.2)
  case resBorrowActivate =>
    intro Γ Α v w α β p f he₀ he₁ hd hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Ty.substSymbolicIds]
    exact .resBorrowActivate rfl rfl (by decide) hd
  case resBorrowRight =>
    intro Γ Α v w α β p f he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Ty.substSymbolicIds]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    intro Γ Α v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc₀ hf
      ihp ihc ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .resLoan rfl rfl hl₀ hl₁
      (ihp hw'.2.2.1 hw.2.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2.2.1 hw'.2.2.2.1 hc.2.2.1 hc'.2.2.1)
      (ihf hw.2.2.2.2 hw'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2)
  case resLoanActivate =>
    intro Γ Α v w α β p c f he₀ he₁ hd hcf hf ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Ty.ClosedIn] at hc
    have hf' := ih
      (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩)
      (by simp only [Ty.ClosedIn]; exact ⟨hc.1, hc.2.1, hc.2.2.1⟩)
    simp only [Ty.substSymbolicIds] at hf' ⊢
    exact .resLoanActivate rfl rfl (by decide) hd
      (namespace_compat hρ hw.2.2.2.1 hw.2.2.2.2 hcf) hf'
  case resLoanDeadRight =>
    intro Γ Α v w α β p c f he₀ he₁ hd hpc hcf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Ty.substSymbolicIds]
    exact .resLoanDeadRight rfl rfl (by decide) hd
      (namespace_compat hρ hw'.2.2.1 hw'.2.2.2.1 hpc)
      (namespace_compat hρ hw'.2.2.2.1 hw'.2.2.2.2 hcf)
  case shrLoanSubsumed =>
    intro Γ Α v w α β τ τ' he₀ he₁ hmem hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Ty.ClosedIn] at hc
    simp only [Ty.substSymbolicIds]
    exact .shrLoanSubsumedOld rfl rfl (by decide) hmem hl (ih hw hw' hc.2 hc')
  case box =>
    intro Γ Α v w τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .box rfl rfl (ih hw hw' hc hc')
  case tuple =>
    intro Γ Α v w vs ws he₀ he₁ hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
    simp only [Ty.substSymbolicIds]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
        (hc _ (List.getElem_mem hi)) (hc' _ (List.getElem_mem (by omega)))
  case bot =>
    intro Γ Α v w τ τ_b he₀ he₁ hf hcb ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Ty.substSymbolicIds]
    exact .botOld rfl rfl (ih hw hc) (hcb.trans (hρ hw (by lcv_close))) nofun
  case mutBorrowDeadRight =>
    intro Γ Α v w α τ_0 τ_p τ_c he₀ he₁ hd hf hpc hcb ih hw hw' hc hc'
    subst he₀; subst he₁
    have hw'' := namespace_wellFormedL hD hρ hw' hc'
    have hρw := hρ hw' (by lcv_close)
    simp only [Ty.substSymbolicIds] at hw'' hρw ⊢
    exact .mutBorrowDeadRightOld rfl rfl (by decide) hd (ih hw hc)
      (Ty.WellFormedL.mutBorrow_iff.mp hw'').1
      ((hρ hw (by lcv_close)).symm.trans (hcb.trans hρw))
  case shrBorrowDeadRight =>
    intro Γ Α v w α τ_0 τ he₀ he₁ hd hf hcb ih hw hw' hc hc'
    subst he₀; subst he₁
    have hρw := hρ hw' (by lcv_close)
    simp only [Ty.substSymbolicIds] at hρw ⊢
    exact .shrBorrowDeadRightOld rfl rfl (by decide) hd (ih hw hc)
      ((hρ hw (by lcv_close)).symm.trans (hcb.trans hρw))
  case mutLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Ty.ClosedIn] at hc
    simp only [Ty.substSymbolicIds]
    exact .mutLoanDeadLeftOld rfl rfl (by decide) hd (ih hw hw' hc.2 hc')
  case shrLoanDeadLeft =>
    intro Γ Α v w α τ τ' he₀ he₁ hd ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw
    simp only [Ty.ClosedIn] at hc
    simp only [Ty.substSymbolicIds]
    exact .shrLoanDeadLeftOld rfl rfl (by decide) hd (ih hw hw' hc.2 hc')
  case mutLoanRightForget =>
    intro Γ Α v w α τ τ' he₀ he₁ ht hf iht ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Ty.ClosedIn] at hc'
    simp only [Ty.substSymbolicIds]
    exact .mutLoanRightForgetOld rfl rfl (by decide) (iht hw hw' hc hc'.2) (ihf hw hc)
  case mutLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Ty.ClosedIn] at hc'
    simp only [Ty.substSymbolicIds]
    exact .mutLoanRightOld rfl rfl (ih hw hw' hc hc'.2)
  case shrLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Ty.ClosedIn] at hc'
    simp only [Ty.substSymbolicIds]
    exact .shrLoanRightOld rfl rfl (ih hw hw' hc hc'.2)
  case adt =>
    intro Γ Α v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
    simp only [Ty.substSymbolicIds]
    refine .adtOld rfl rfl hd hlenα hl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact SubtypeMode.casesOn_elimSym (R := fun a => SubtypeMV D Δ Γ a _ _ _)
      (Q := fun a => SubtypeMV D Δ Γ a (T_d.tyVarVariance i) vs[i] (ws[i]'(by omega)))
      (ih i hi)
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
  case cons =>
    intro Γ Α v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
    simp only [Ty.substSymbolicIds]
    refine .cons rfl rfl hlent ht (by simpa using hlenv) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi))
        (hw'.2.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega)))
  case consAdt =>
    intro Γ Α v w T T_d n αs ts us vs fs
      he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hcar hex hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Ty.WellFormedL.adt_iff.mp hw').2
    have hvals := (Ty.WellFormedL.cons_iff.mp hw).2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc
      exact hc.2
    simp only [Ty.substSymbolicIds]
    refine .consAdtOld rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_ (by simpa using hcar) hex
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega))) (by lcv_close))
    · simpa only [List.length_map, TypeDecl.fieldTypes_eq_substDecl] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw'.toLayout hc') i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield.toL
        (hlcv _ (List.getElem_mem hi)) hfield.closed
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw' hn i hk Γ Α).1
      simpa only [List.getElem_map] using SubtypeM.trans hren hbridge
  case adtStruct =>
    intro Γ Α v w T T_d αs ts us vs fs
      he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hcar hex hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Ty.WellFormedL.adt_iff.mp hw).2
    have hvals := (Ty.WellFormedL.cons_iff.mp hw').2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc'
      exact hc'.2
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Ty.substSymbolicIds]
    refine .adtStructOld rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_ (by simpa using hcar) hex
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi)) (by lcv_close)).symm.trans (ht i hi)
    · simpa only [List.length_map, TypeDecl.fieldTypes_eq_substDecl] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hi
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw.toLayout hc) i hk
      have hren := ih i hk hfield.toL (hvals _ (List.getElem_mem (by omega))) hfield.closed
        (hlcv _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hc hw hn i hk Γ Α).2
      simpa only [List.getElem_map] using SubtypeM.trans hbridge hren
  case symbolicElim =>
    intro Γ Α v w s l he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Ty.substSymbolicIds]
    exact .symbolicElim rfl rfl (by decide)
  case symbolicSubtype =>
    intro Γ Α v w s l l' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Ty.substSymbolicIds]
    exact .symbolicSubtype rfl rfl (by decide) ht
  case ifThenElse =>
    intro Γ Α v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1) (ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2)
  case covariant =>
    intro Γ v w ht ih hw hw' hc hc'
    exact .covariant (ih hw hw' hc hc')
  case contravariant =>
    intro Γ v w ht ih hw hw' hc hc'
    exact .contravariant (ih hw' hw hc' hc)
  case invariant =>
    intro Γ v w h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    exact .invariant (ih₀ hw hw' hc hc') (ih₁ hw' hw hc' hc)
  case fnRefl =>
    intro Γ Α v w he hw hw' hc hc'
    subst he
    exact .refl
  case fnLiteralValue =>
    intro Γ Α v w lit he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    cases lit with
    | bool b =>
      simp only [Literal.Val.toType, Ty.substSymbolicIds]
      exact .literalValue rfl rfl
    | int τ_int n =>
      simp only [Literal.Val.toType, Ty.substSymbolicIds]
      exact .literalValue rfl rfl
  case fnMutBorrow =>
    intro Γ Α v w α β p p' c c' he₀ he₁ hl hp hc₀ ihp ihc hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .mutBorrow rfl rfl hl
      (ihp hw'.2.1 hw.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2 hw'.2.2 hc.2.2 hc'.2.2)
  case fnShrBorrow =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ihs hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .shrBorrow rfl rfl hl (ihs hw hw' hc.2 hc'.2)
  case fnMutLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .mutLoan rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case fnShrLoan =>
    intro Γ Α v w α β τ τ' he₀ he₁ hl ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .shrLoanOld rfl rfl hl (ih hw hw' hc.2 hc'.2)
  case fnResBorrow =>
    intro Γ Α v w α α' β β' p p' f f' he₀ he₁ hl₀ hl₁ hp hf ihp ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .resBorrow rfl rfl hl₀ hl₁
      (ihp hw.2.1 hw'.2.1 hc.2.1 hc'.2.1) (ihf hw'.2.2 hw.2.2 hc'.2.2.2 hc.2.2.2)
  case fnResBorrowRight =>
    intro Γ Α v w α β p f he₀ he₁ hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Ty.substSymbolicIds]
    exact .resBorrowRight rfl rfl
  case fnResLoan =>
    intro Γ Α v w α α' β β' p p' c c' f f' he₀ he₁ hl₀ hl₁ hp hc₀ hf
      ihp ihc ihf hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .resLoan rfl rfl hl₀ hl₁
      (ihp hw'.2.2.1 hw.2.2.1 hc'.2.1 hc.2.1) (ihc hw.2.2.2.1 hw'.2.2.2.1 hc.2.2.1 hc'.2.2.1)
      (ihf hw.2.2.2.2 hw'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2)
  case fnBox =>
    intro Γ Α v w τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .box rfl rfl (ih hw hw' hc hc')
  case fnTuple =>
    intro Γ Α v w vs ws he₀ he₁ hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
    simp only [Ty.substSymbolicIds]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))
        (hc _ (List.getElem_mem hi)) (hc' _ (List.getElem_mem (by omega)))
  case fnBot =>
    intro Γ Α v w τ τ_b he₀ he₁ hf hcb hside ih hw hw' hc hc'
    subst he₀; subst he₁
    simp only [Ty.substSymbolicIds]
    exact .botOld rfl rfl (ih hw hc) (hcb.trans (hρ hw (by lcv_close)))
      (fun _ => by
        obtain ⟨τ'', h''⟩ := hside rfl
        exact ⟨τ'', by rw [h'']; simp only [Ty.substSymbolicIds]⟩)
  case fnMutLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Ty.ClosedIn] at hc'
    simp only [Ty.substSymbolicIds]
    exact .mutLoanRightOld rfl rfl (ih hw hw' hc hc'.2)
  case fnShrLoanRight =>
    intro Γ Α v w α τ τ' he₀ he₁ ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw'
    simp only [Ty.ClosedIn] at hc'
    simp only [Ty.substSymbolicIds]
    exact .shrLoanRightOld rfl rfl (ih hw hw' hc hc'.2)
  case fnAdt =>
    intro Γ Α v w T T_d αs αs' vs ws he₀ he₁ hd hlenα hl hlen ht ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
    simp only [Ty.substSymbolicIds]
    refine .adtOld rfl rfl hd hlenα hl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact SubtypeMode.casesOn_elimSym (R := fun a => SubtypeMV D Δ Γ a _ _ _)
      (Q := fun a => SubtypeMV D Δ Γ a (T_d.tyVarVariance i) vs[i] (ws[i]'(by omega)))
      (ih i hi)
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
      (fun _ h => h (hw.2 _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega))))
  case fnCons =>
    intro Γ Α v w T n ts us vs ws he₀ he₁ hlent ht hlenv hv ih hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn, Tys.LC_iff] at hc hc'
    simp only [Ty.substSymbolicIds]
    refine .cons rfl rfl hlent ht (by simpa using hlenv) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi))
        (hw'.2.2 _ (List.getElem_mem (by omega)))
        (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem (by omega)))
  case fnConsAdt =>
    intro Γ Α v w T T_d n αs ts us vs fs
      he₀ he₁ hd hlenα hlent ht hn hf hlenv hv ih hcar hex hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Ty.WellFormedL.adt_iff.mp hw').2
    have hvals := (Ty.WellFormedL.cons_iff.mp hw).2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc
      exact hc.2
    simp only [Ty.substSymbolicIds]
    refine .consAdtOld rfl rfl hd hlenα (by simpa using hlent) ?_ hn rfl ?_ ?_ (by simpa using hcar) hex
    · intro i hi
      simp only [List.getElem_map]
      exact (ht i hi).trans (hρ (hargs _ (List.getElem_mem (by omega))) (by lcv_close))
    · simpa only [List.length_map, TypeDecl.fieldTypes_eq_substDecl] using hlenv
    · intro i hi
      simp only [List.length_map] at hi
      have hk : i < (T_d.fieldTypes n αs us).length := by omega
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw'.toLayout hc') i hk
      have hren := ih i hi (hvals _ (List.getElem_mem hi)) hfield.toL
        (hlcv _ (List.getElem_mem hi)) hfield.closed
      have hbridge := (namespace_field_subtypes hD hρ hd hc' hw' hn i hk Γ Α .fnptr).1
      simpa only [List.getElem_map] using SubtypeM.trans hren hbridge
  case fnAdtStruct =>
    intro Γ Α v w T T_d αs ts us vs fs
      he₀ he₁ hd hlenα hone hlent ht hf hlenv hv ih hcar hex hw hw' hc hc'
    subst he₀; subst he₁; subst hf
    have hargs := (Ty.WellFormedL.adt_iff.mp hw).2
    have hvals := (Ty.WellFormedL.cons_iff.mp hw').2.2
    have hlcv : ∀ x ∈ vs, x.ClosedIn [] := by
      simp only [Ty.ClosedIn, Tys.LC_iff] at hc'
      exact hc'.2
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Ty.substSymbolicIds]
    refine .adtStructOld rfl rfl hd hlenα hone (by simpa using hlent) ?_ rfl ?_ ?_ (by simpa using hcar) hex
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (hρ (hargs _ (List.getElem_mem hi)) (by lcv_close)).symm.trans (ht i hi)
    · simpa only [List.length_map, TypeDecl.fieldTypes_eq_substDecl] using hlenv
    · intro i hi
      have hk : i < (T_d.fieldTypes 0 αs ts).length := by
        simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hi
      have hfield := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw.toLayout hc) i hk
      have hren := ih i hk hfield.toL (hvals _ (List.getElem_mem (by omega))) hfield.closed
        (hlcv _ (List.getElem_mem (by omega)))
      have hbridge := (namespace_field_subtypes hD hρ hd hc hw hn i hk Γ Α .fnptr).2
      simpa only [List.getElem_map] using SubtypeM.trans hbridge hren
  case fnFnPtr =>
    intro Γ Γ_fb Γ' Γ₃ Α v w γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv₀ hv₁ hlen hfr
      hC'cl hΓ' hδ hΓ₃ hιlen hιlive hCcl hsat hs h ihs ih
      hw hw' hc hc'
    subst hΓ_fb
    unfold Ty.replaceDead at hv₀ hv₁
    have hcm := (Ty.closedIn_mapOptLifetimes_iff (Γ.replaceDead γ) v).mpr hc
    have hcm' := (Ty.closedIn_mapOptLifetimes_iff (Γ.replaceDead γ) w).mpr hc'
    have hwm := (Ty.WellFormedL.mapOptLifetimes_iff hD v (Γ.replaceDead γ) hc).mpr hw
    have hwm' := (Ty.WellFormedL.mapOptLifetimes_iff hD w (Γ.replaceDead γ) hc').mpr hw'
    rw [hv₀] at hcm hwm
    rw [hv₁] at hcm' hwm'
    have hβ : (βs.map some).length = n' := by rw [List.length_map]; exact hfr.1
    have hι : (ιs.map some).length = n := by rw [List.length_map]; exact hιlen
    obtain ⟨-, hwf, hw₀⟩ := (Ty.WellFormedL.fnPtr_iff_at hD ιs hιlen hcm).mp hwm
    obtain ⟨-, hwf', hw₀'⟩ := (Ty.WellFormedL.fnPtr_iff_at hD βs hfr.1 hcm').mp hwm'
    simp only [Ty.ClosedIn, Tys.LC_iff] at hcm hcm'
    refine .fnPtrOld (n := n) (n' := n') (C := C) (C' := C') (τs := τs.map (Ty.substSymbolicIds ρ))
      (τs' := τs'.map (Ty.substSymbolicIds ρ)) (τ := τ.substSymbolicIds ρ) (τ' := τ'.substSymbolicIds ρ)
      ?_ rfl ?_ ?_ (by simpa only [List.length_map] using hlen) ?_ hC'cl hΓ' ?_ hΓ₃ hιlen hιlive
      hCcl hsat ?_ ?_
    · rw [Ty.lifetimes_substSymbolicIds, Ty.lifetimes_substSymbolicIds]
      exact hγ
    · unfold Ty.replaceDead; rw [← Ty.substSymbolicIds_mapOptLifetimes, hv₀]
      simp only [Ty.substSymbolicIds]
    · unfold Ty.replaceDead; rw [← Ty.substSymbolicIds_mapOptLifetimes, hv₁]
      simp only [Ty.substSymbolicIds]
    · rw [Ty.lifetimes_substSymbolicIds, Ty.lifetimes_substSymbolicIds]
      exact hfr
    · rw [Ty.lifetimes_substSymbolicIds, Ty.lifetimes_substSymbolicIds]
      exact hδ
    · intro k hk
      simp only [List.length_map] at hk
      have hk' : k < τs'.length := by omega
      simp only [List.getElem_map, ← Ty.substSymbolicIds_openBody ρ]
      exact ihs k hk (hwf' _ (List.getElem_mem hk')) (hwf _ (List.getElem_mem hk))
        (Ty.LC_openBody hβ (hcm'.2.1 _ (List.getElem_mem hk')))
        (Ty.LC_openBody hι (hcm.2.1 _ (List.getElem_mem hk)))
    · simp only [← Ty.substSymbolicIds_openBody ρ]
      exact ih hw₀ hw₀' (Ty.LC_openBody hι hcm.2.2) (Ty.LC_openBody hβ hcm'.2.2)
  case fnIfThenElse =>
    intro Γ Α v w v₀ v₁ w₀ w₁ s he₀ he₁ h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    subst he₀; subst he₁
    unfold_wfr hw hw'
    simp only [Ty.ClosedIn] at hc hc'
    simp only [Ty.substSymbolicIds]
    exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 hc.1 hc'.1) (ih₁ hw.2.2 hw'.2.2 hc.2 hc'.2)
  case fnCovariant =>
    intro Γ v w ht ih hw hw' hc hc'
    exact .covariant (ih hw hw' hc hc')
  case fnContravariant =>
    intro Γ v w ht ih hw hw' hc hc'
    exact .contravariant (ih hw' hw hc' hc)
  case fnInvariant =>
    intro Γ v w h₀ h₁ ih₀ ih₁ hw hw' hc hc'
    exact .invariant (ih₀ hw hw' hc hc') (ih₁ hw' hw hc' hc)
  case fVar =>
    intro Γ Α inside v name he hf hw hc
    subst he
    simp only [Ty.substSymbolicIds]
    exact .var rfl hf
  case fBox =>
    intro Γ Α inside v τ he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Ty.ClosedIn] at hc
    simp only [Ty.substSymbolicIds]
    exact .box rfl (ih hw hc)
  case fTuple =>
    intro Γ Α inside v vs he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Ty.ClosedIn, Tys.LC_iff] at hc
    simp only [Ty.substSymbolicIds]
    refine .tuple rfl ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw _ (List.getElem_mem hi)) (hc _ (List.getElem_mem hi))
  case fLit =>
    intro Γ Α inside v l he hw hc
    subst he
    simp only [Ty.substSymbolicIds]
    exact .lit rfl
  case fMutBorrow =>
    intro Γ Α inside v β p c he ht hf iht ihf hw hc
    subst he
    unfold_wfr hw
    simp only [Ty.ClosedIn] at hc
    simp only [Ty.substSymbolicIds]
    exact .mutBorrow rfl (iht hw.2.2 hw.2.1 hc.2.2 hc.2.1) (ihf hw.2.2 hc.2.2)
  case fShrBorrow =>
    intro Γ Α inside v β τ he hw hc
    subst he
    simp only [Ty.substSymbolicIds]
    exact .shrBorrow rfl
  case fMutLoan =>
    intro Γ Α inside v β τ he hf hi ih hw hc
    subst he
    unfold_wfr hw
    simp only [Ty.ClosedIn] at hc
    simp only [Ty.substSymbolicIds]
    exact .mutLoan rfl (ih hw hc.2) hi
  case fShrLoan =>
    intro Γ Α inside v β τ he hf hi ih hw hc
    subst he
    unfold_wfr hw
    simp only [Ty.ClosedIn] at hc
    simp only [Ty.substSymbolicIds]
    exact .shrLoanOld rfl (ih hw hc.2) hi
  case fResBorrow =>
    intro Γ Α inside v α β p f he hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Ty.ClosedIn] at hc
    have hf' := ih
      (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hw.1.symm, hw.2.2, hw.2.1⟩)
      ⟨hc.2.2.1, hc.2.2.2, hc.2.1⟩
    simp only [Ty.substSymbolicIds] at hf' ⊢
    exact .resBorrow rfl hf'
  case fResLoan =>
    intro Γ Α inside v α β p c f he hp hf ihp ihf hw hc
    subst he
    unfold_wfr hw
    simp only [Ty.ClosedIn] at hc
    have hp' := ihp
      (Ty.WellFormedL.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩)
      ⟨hc.1, hc.2.1, hc.2.2.1⟩
    have hf' := ihf
      (Ty.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2) ⟨hc.2.2.2.1, hc.2.2.2.2⟩
    simp only [Ty.substSymbolicIds] at hp' hf' ⊢
    exact .resLoan rfl hp' hf'
  case fAdt =>
    intro Γ Α inside v T T_d αs ts he hd hlenα hlenτ hl hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Ty.ClosedIn, Tys.LC_iff] at hc
    simp only [Ty.substSymbolicIds]
    refine .adt rfl hd hlenα (by simpa using hlenτ) hl ?_
    intro i hi hcf
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi hcf (hw.2 _ (List.getElem_mem hi)) (hc.2 _ (List.getElem_mem hi))
  case fCons =>
    intro Γ Α inside v T T_d n ts vs he hd hlenτ hn hlenυ hf ih hw hc
    subst he
    unfold_wfr hw
    simp only [Ty.ClosedIn, Tys.LC_iff] at hc
    simp only [Ty.substSymbolicIds]
    refine .cons rfl hd hlenτ hn (by simpa using hlenυ) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih i hi (hw.2.2 _ (List.getElem_mem hi)) (hc.2 _ (List.getElem_mem hi))
  case fStruct =>
    intro Γ Α inside v T T_d αs ts fs he hd hlenα hlenτ hone hefields hf ih hex hw hc
    subst he; subst hefields
    have hn : 0 < T_d.constructors.length := by omega
    simp only [Ty.substSymbolicIds]
    refine .structOld rfl hd hlenα (by simpa using hlenτ) hone rfl ?_ hex
    intro i hi
    have hk : i < (T_d.fieldTypes 0 αs ts).length := by
      simpa only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] using hi
    have hfieldWf := TypeDecl.fieldTypes_wellFormedLayout hD hd (hw.toLayout hc) i hk
    have hren := ih i hk hfieldWf.toL hfieldWf.closed
    have hbridge := namespace_field_subtypes hD hρ hd hc hw hn i hk Γ Α
    exact Forgettable.of_subtype hbridge.2 hren
  case fSubtype =>
    intro Γ Α inside τ τ' ht _ iht ihf hw hc
    have hc' := (ht.closed_iff hD).mp hc
    have hw' := (ht.wellFormedL_iff hD hc).mp hw
    exact .subtype (iht hw hw' hc hc') (ihf hw' hc')
  case fBot =>
    intro Γ Α inside v τ he hw hc
    subst he
    simp only [Ty.substSymbolicIds]
    exact .bot rfl
  case fSymbolic =>
    intro Γ Α inside v s l he hw hc
    subst he
    simp only [Ty.substSymbolicIds]
    exact .symbolic rfl
  case fIfThenElse =>
    intro Γ Α inside v v₀ v₁ s he h₀ h₁ ih₀ ih₁ hw hc
    subst he
    unfold_wfr hw
    simp only [Ty.ClosedIn] at hc
    simp only [Ty.substSymbolicIds]
    exact .ifThenElse rfl (ih₀ hw.2.1 hc.1) (ih₁ hw.2.2 hc.2)
  case fnPtr =>
    intro Γ Γ_fb Γ' Γ₃ Α v w γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv₀ hv₁ hlen hfr
      hC'cl hΓ' hδ hΓ₃ hιlen hιlive hCcl hsat hs h ihs ih
      hw hw' hc hc'
    subst hΓ_fb
    unfold Ty.replaceDead at hv₀ hv₁
    have hcm := (Ty.closedIn_mapOptLifetimes_iff (Γ.replaceDead γ) v).mpr hc
    have hcm' := (Ty.closedIn_mapOptLifetimes_iff (Γ.replaceDead γ) w).mpr hc'
    have hwm := (Ty.WellFormedL.mapOptLifetimes_iff hD v (Γ.replaceDead γ) hc).mpr hw
    have hwm' := (Ty.WellFormedL.mapOptLifetimes_iff hD w (Γ.replaceDead γ) hc').mpr hw'
    rw [hv₀] at hcm hwm
    rw [hv₁] at hcm' hwm'
    have hβ : (βs.map some).length = n' := by rw [List.length_map]; exact hfr.1
    have hι : (ιs.map some).length = n := by rw [List.length_map]; exact hιlen
    obtain ⟨-, hwf, hw₀⟩ := (Ty.WellFormedL.fnPtr_iff_at hD ιs hιlen hcm).mp hwm
    obtain ⟨-, hwf', hw₀'⟩ := (Ty.WellFormedL.fnPtr_iff_at hD βs hfr.1 hcm').mp hwm'
    simp only [Ty.ClosedIn, Tys.LC_iff] at hcm hcm'
    refine .fnPtrOld (n := n) (n' := n') (C := C) (C' := C') (τs := τs.map (Ty.substSymbolicIds ρ))
      (τs' := τs'.map (Ty.substSymbolicIds ρ)) (τ := τ.substSymbolicIds ρ) (τ' := τ'.substSymbolicIds ρ)
      ?_ rfl ?_ ?_ (by simpa only [List.length_map] using hlen) ?_ hC'cl hΓ' ?_ hΓ₃ hιlen hιlive
      hCcl hsat ?_ ?_
    · rw [Ty.lifetimes_substSymbolicIds, Ty.lifetimes_substSymbolicIds]
      exact hγ
    · unfold Ty.replaceDead; rw [← Ty.substSymbolicIds_mapOptLifetimes, hv₀]
      simp only [Ty.substSymbolicIds]
    · unfold Ty.replaceDead; rw [← Ty.substSymbolicIds_mapOptLifetimes, hv₁]
      simp only [Ty.substSymbolicIds]
    · rw [Ty.lifetimes_substSymbolicIds, Ty.lifetimes_substSymbolicIds]
      exact hfr
    · rw [Ty.lifetimes_substSymbolicIds, Ty.lifetimes_substSymbolicIds]
      exact hδ
    · intro k hk
      simp only [List.length_map] at hk
      have hk' : k < τs'.length := by omega
      simp only [List.getElem_map, ← Ty.substSymbolicIds_openBody ρ]
      exact ihs k hk (hwf' _ (List.getElem_mem hk')) (hwf _ (List.getElem_mem hk))
        (Ty.LC_openBody hβ (hcm'.2.1 _ (List.getElem_mem hk')))
        (Ty.LC_openBody hι (hcm.2.1 _ (List.getElem_mem hk)))
    · simp only [← Ty.substSymbolicIds_openBody ρ]
      exact ih hw₀ hw₀' (Ty.LC_openBody hι hcm.2.2) (Ty.LC_openBody hβ hcm'.2.2)
  case fFnPtr =>
    intro Γ Α inside v n C τs τ he hw hc
    subst he
    simp only [Ty.substSymbolicIds]
    exact .fnPtr rfl

theorem SharedSubtype.substSymbolicIds_of_compatRec
    {Δ : TyVarCtx} {Γ : LftCtx} {v w : Ty}
    (h : SharedSubtype D Δ Γ v w) (hw : v.WellFormedL D Δ)
    (hcv : v.Closed) (hcw : w.Closed) :
    SharedSubtype D Δ Γ (v.substSymbolicIds ρ) (w.substSymbolicIds ρ) := by
  have hw' := (h.wellFormedL_iff hD hcv).mp hw
  have hmain := (subtypeBlock_substSymbolicIds hD hρ).1 h hw hw' hcv hcw
  rwa [Ty.sanitize_of_LC v [] hcv, Ty.sanitize_of_LC w [] hcw] at hmain

theorem Subtype.substSymbolicIds_of_compatRec
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v w : Ty}
    (h : Subtype D Δ Γ Α v w) (hw : v.WellFormedL D Δ)
    (hcv : v.Closed) (hcw : w.Closed) :
    Subtype D Δ Γ Α (v.substSymbolicIds ρ) (w.substSymbolicIds ρ) := by
  have hw' := (h.wellFormedL_iff hD hcv).mp hw
  have hmain := (subtypeBlock_substSymbolicIds hD hρ).2.1 h hw hw' hcv hcw
  rwa [Ty.sanitize_of_LC v [] hcv, Ty.sanitize_of_LC w [] hcw] at hmain

theorem Forgettable.substSymbolicIds_of_compatRec
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty}
    (h : Forgettable D Δ Γ Α inside v) (hw : v.WellFormedL D Δ) (hc : v.Closed) :
    Forgettable D Δ Γ Α inside (v.substSymbolicIds ρ) := by
  have hmain := (subtypeBlock_substSymbolicIds hD hρ).2.2.2 h hw hc
  rwa [Ty.sanitize_of_LC v [] hc] at hmain

theorem Forgettable.substSymbolicIds_of_compat
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty}
    (h : Forgettable D Δ Γ Α inside v) (hw : v.WellFormed D Δ) :
    Forgettable D Δ Γ Α inside (v.substSymbolicIds ρ) :=
  h.substSymbolicIds_of_compatRec hD hρ hw.toL hw.closed

end NamespaceTransport

end BorrowCheck.BC
