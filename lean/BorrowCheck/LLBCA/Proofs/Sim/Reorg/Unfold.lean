module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FrzPersistSteps
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Fold
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldHide
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.UnfoldPromise
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RenameInv
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RevealCoverHctx
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.NotSubject
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitHTransports
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedFormSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FormTransfer
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillStepTransports
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersReveal252
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.UnfoldRevealOpen279
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UpIsolated

/-!
# Reorg-Unfold with existential lifetimes

The reverse of `Fold.lean`. After the normalization of `RenameInv.lean` (Reorg-SubstLifetimes
mapping the hidden lifetimes of the folded value to BC's fresh names `γ⃗`), LLBCα Reorg-Unfold
is the write of the constructor application with the same fields at the folded value's path,
in the context `Γ ∪ {γ⃗, ∅}`. The extended context `Γ ∪ {hidden(Ω), ∅}` is unchanged by the
reveal (`extend_extend_nil_eq`), so the unfold is a write that keeps the children of the
written node in a fixed context, and `sim_inv` follows as for the fold (`unfold_plain_sim`),
given the facts that the reveal needs about the exposed fields: the lifetimes BC sees in them
are not hidden by another folded value, and their initial lifetimes hidden by another folded
value are protected once `γ⃗` is live.
-/


@[expose] public section

namespace BorrowCheck.LLBCA

/-- `Γ ∪ {γ⃗, ∅} ∪ {Y, ∅} = Γ ∪ {X, ∅}` whenever `X` holds exactly `Y` and `γ⃗`. -/
theorem extend_extend_nil_eq {Γ : BC.LftCtx} {γs X Y : List Lifetime}
    (h : ∀ a, a ∈ X ↔ a ∈ Y ∨ a ∈ γs) :
    (Γ.extend γs []).extend Y [] = Γ.extend X [] := by
  apply BC.LftCtx.ext
  · ext a
    rw [BC.LftCtx.extend_nil_live, BC.LftCtx.extend_nil_live, BC.LftCtx.extend_nil_live, h]
    tauto
  · rw [BC.LftCtx.extend_nil_frozen, BC.LftCtx.extend_nil_frozen, BC.LftCtx.extend_nil_frozen]
  · ext c
    rw [BC.LftCtx.mem_extend_nil_constraints, BC.LftCtx.mem_extend_nil_constraints,
      BC.LftCtx.mem_extend_nil_constraints]

/-- `extendUp Γ γs U` keeps `Γ.frozen` unchanged when every `c ∈ U` has `c.shorter ∈ γs` and
    `c.longer ∈ Γ.live`. -/
theorem extendUp_frozen {Γ : BC.LftCtx} {γs : List Lifetime} {U : Finset BC.LftConstraint}
    (hU : ∀ c ∈ U, c.shorter ∈ γs.toFinset ∧ c.longer ∈ Γ.live) :
    (extendUp Γ γs U).frozen = Γ.frozen := by
  unfold extendUp
  rw [BC.LftCtx.extend_eq_killSet]
  have hk : Γ.extendKilled γs (U.toList.map fun c => ⟨some c.shorter, some c.longer⟩) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨_, c', hc', _, hd⟩ := BC.LftCtx.mem_extendKilled.mp hx
    obtain ⟨d, hdU, rfl⟩ := List.mem_map.mp hc'
    exact BC.LftDead.not_live hd
      (Finset.mem_union_left _ (hU d (Finset.mem_toList.mp hdU)).2)
  rw [hk]
  ext x
  simp [BC.LftCtx.kill, BC.LftCtx.extendPre]

/-- Exact equality of hidden extensions across `Reorg-Unfold`: every upward constraint `c ∈ U`
    moves from `Env.hctxUp Γ Ω` into `(extendUp Γ γs U).constraints`, and `extendUp` kills no
    lifetime. -/
theorem extendUp_hctx_eq {Γ : BC.LftCtx} {Ω Ω' : Env} {γs : List Lifetime}
    (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω) (hfU : (γs, none) ∈ Ω.folds)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω'.hidden ∨ a ∈ γs)
    (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    let U := Ω.upConstraints.filter fun c => c.shorter ∈ γs.toFinset
    Env.hctx (extendUp Γ γs U) (Ω'.withUp (Ω.upConstraints \ U)) = Env.hctx Γ Ω := by
  intro U
  let Ω_u := Ω'.withUp (Ω.upConstraints \ U)
  have hU : ∀ c ∈ U, c.shorter ∈ γs.toFinset ∧ c.longer ∈ Γ.live := fun c hc => by
    obtain ⟨hcΩ, hcs⟩ := Finset.mem_filter.mp hc
    exact ⟨hcs, (hup.1 c hcΩ).2⟩
  have hlive_u : (extendUp Γ γs U).live = Γ.live ∪ γs.toFinset := extendUp_live hU
  have hfrz_u : (extendUp Γ γs U).frozen = Γ.frozen := extendUp_frozen hU
  have hhid_eq : Ω_u.hidden = Ω'.hidden := rfl
  have hanc_eq : Ω_u.anchors = Ω'.anchors := rfl
  apply BC.LftCtx.ext
  · ext a
    rw [Env.hctx_live_mem_iff, Env.hctx_live_mem_iff, hlive_u, hhid_eq, Finset.mem_union,
      List.mem_toFinset, hmemH]
    tauto
  · rw [Env.hctx_frozen, Env.hctx_frozen, hfrz_u]
    congr 1
    ext a
    simp only [Env.frz, Env.mem_reach]
    constructor
    · rintro ⟨ζ, hζ, ht⟩
      refine ⟨ζ, hfrz_u ▸ hζ, ?_⟩
      induction ht with
      | single hs =>
          have ha := (hA _).mp hs.1
          exact .single ⟨ha, Env.mem_hidden_of_mem_anchors ha⟩
      | tail _ hs ih =>
          have ha := (hA _).mp hs.1
          exact ih.tail ⟨ha, Env.mem_hidden_of_mem_anchors ha⟩
    · rintro ⟨ζ, hζ, ht⟩
      refine ⟨ζ, hfrz_u.symm ▸ hζ, ?_⟩
      induction ht with
      | single hs =>
          have hne : ∀ b, (ζ, b) ∈ Ω.anchors → b ∈ Ω'.hidden := fun b hb =>
            ((hmemH b).mp (Env.mem_hidden_of_mem_anchors hb)).resolve_right fun hγ =>
              Env.not_anchor_target_of_fold_none hhw.1 hfU hγ ζ hb
          exact .single ⟨(hA _).mpr hs.1, hne _ hs.1⟩
      | tail _ hs ih =>
          have hne : ∀ u b, (u, b) ∈ Ω.anchors → b ∈ Ω'.hidden := fun u b hb =>
            ((hmemH b).mp (Env.mem_hidden_of_mem_anchors hb)).resolve_right fun hγ =>
              Env.not_anchor_target_of_fold_none hhw.1 hfU hγ u hb
          exact ih.tail ⟨(hA _).mpr hs.1, hne _ _ hs.1⟩
  · ext c
    rw [Env.mem_hctx_constraints, Env.mem_hctx_constraints, mem_extendUp_constraints hU,
      hlive_u, hhid_eq, hanc_eq]
    constructor
    · rintro ((hcΓ | hcU) | ⟨hanc, hsrc⟩ | ⟨hcu, hsh, hlg, hnh⟩)
      · exact .inl hcΓ
      · obtain ⟨hcΩ, hcs⟩ := Finset.mem_filter.mp hcU
        have hlgΓ : c.longer ∈ Γ.live := (hup.1 c hcΩ).2
        exact .inr (.inr ⟨hcΩ, (hmemH _).mpr (.inr (List.mem_toFinset.mp hcs)), hlgΓ,
          fun hm => hhw.not_live _ hm hlgΓ⟩)
      · refine .inr (.inl ⟨(hA _).mp hanc, ?_⟩)
        rcases hsrc with hsrc | hsrc
        · rcases Finset.mem_union.mp hsrc with hΓ | hγ
          · exact .inl hΓ
          · exact .inr ((hmemH _).mpr (.inr (List.mem_toFinset.mp hγ)))
        · exact .inr ((hmemH _).mpr (.inl hsrc))
      · obtain ⟨hcΩ, -⟩ := Finset.mem_sdiff.mp hcu
        have hlgΓ : c.longer ∈ Γ.live := (hup.1 c hcΩ).2
        exact .inr (.inr ⟨hcΩ, (hmemH _).mpr (.inl hsh), hlgΓ,
          fun hm => hhw.not_live _ hm hlgΓ⟩)
    · rintro (hcΓ | ⟨hanc, hsrc⟩ | ⟨hcΩ, hsh, hlg, hnh⟩)
      · exact .inl (.inl hcΓ)
      · refine .inr (.inl ⟨(hA _).mpr hanc, ?_⟩)
        rcases hsrc with hΓ | hH
        · exact .inl (Finset.mem_union_left _ hΓ)
        · rcases (hmemH _).mp hH with hH' | hγ
          · exact .inr hH'
          · exact .inl (Finset.mem_union_right _ (List.mem_toFinset.mpr hγ))
      · by_cases hcs : c.shorter ∈ γs
        · exact .inl (.inr (Finset.mem_filter.mpr ⟨hcΩ, List.mem_toFinset.mpr hcs⟩))
        · refine .inr (.inr ⟨Finset.mem_sdiff.mpr ⟨hcΩ, fun hU' =>
              hcs (List.mem_toFinset.mp (Finset.mem_filter.mp hU').2)⟩,
            ((hmemH _).mp hsh).resolve_right hcs, Finset.mem_union_left _ hlg,
            fun hm => hnh ((hmemH _).mpr (.inl hm))⟩)

/-- `Ω'.withUp (Ω.upConstraints \ U)` has the same `Env.hctx` in `extendUp Γ γs U` as `Ω'` itself
    (since `U`'s sources are in `γs`, disjoint from `Ω'.hidden`, so `Env.hctxUp` already filters
    them out). -/
theorem extendUp_hctx_withUp_eq {Γ : BC.LftCtx} {Ω Ω' : Env} {γs : List Lifetime}
    (hγnh : ∀ a ∈ γs, a ∉ Ω'.hidden) (hupEq : Ω'.upConstraints = Ω.upConstraints) :
    let U := Ω.upConstraints.filter fun c => c.shorter ∈ γs.toFinset
    Env.hctx (extendUp Γ γs U) Ω' = Env.hctx (extendUp Γ γs U) (Ω'.withUp (Ω.upConstraints \ U)) := by
  intro U
  apply BC.LftCtx.ext
  · rfl
  · rfl
  · ext c
    rw [Env.mem_hctx_constraints, Env.mem_hctx_constraints]
    have hup_iff : (c ∈ Ω'.upConstraints ∧ c.shorter ∈ Ω'.hidden ∧
        c.longer ∈ (extendUp Γ γs U).live ∧ c.longer ∉ Ω'.hidden) ↔
      (c ∈ (Ω'.withUp (Ω.upConstraints \ U)).upConstraints ∧ c.shorter ∈ (Ω'.withUp (Ω.upConstraints \ U)).hidden ∧
        c.longer ∈ (extendUp Γ γs U).live ∧ c.longer ∉ (Ω'.withUp (Ω.upConstraints \ U)).hidden) := by
      simp only [Env.upConstraints_withUp, Finset.mem_sdiff, hupEq]
      constructor
      · rintro ⟨hcΩ, hsh, hlg, hnh⟩
        exact ⟨⟨hcΩ, fun h => hγnh _ (List.mem_toFinset.mp (Finset.mem_filter.mp h).2) hsh⟩,
          hsh, hlg, hnh⟩
      · rintro ⟨⟨hcΩ, _⟩, hsh, hlg, hnh⟩
        exact ⟨hcΩ, hsh, hlg, hnh⟩
    exact Iff.or Iff.rfl (Iff.or Iff.rfl hup_iff)

/-- `TyVarCtx.WellFormed` transfers from `Γ` to `extendUp Γ γs U`: `frozen` is unchanged and
    derivability between frozen lifetimes is identical (`BC.LftLe.extendUp_of_live`). -/
theorem TyVarCtx.WellFormed.extendUp_of {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} {U : Finset BC.LftConstraint}
    (hU : ∀ c ∈ U, c.shorter ∈ γs.toFinset ∧ c.longer ∈ Γ.live)
    (hfresh : ∀ γ ∈ γs, γ ∉ Γ.live) (hw : TyVarCtx.WellFormed D Δ Γ) :
    TyVarCtx.WellFormed D Δ (extendUp Γ γs U) := by
  have hfrz : (extendUp Γ γs U).frozen = Γ.frozen := extendUp_frozen hU
  have hsubC : Γ.constraints ⊆ (extendUp Γ γs U).constraints :=
    fun d hd => (mem_extendUp_constraints hU).mpr (.inl hd)
  have hfrzOnly : (extendUp Γ γs U).frozenOnly = Γ.frozenOnly := by
    apply BC.LftCtx.ext
    · exact hfrz
    · exact hfrz
    · ext c
      rw [BC.LftCtx.mem_constraints_frozenOnly, BC.LftCtx.mem_constraints_frozenOnly, hfrz]
      constructor
      · rintro ⟨h1, h2, hle⟩
        exact ⟨h1, h2, BC.LftLe.extendUp_of_live hU hfresh hle c.shorter rfl (Γ.frozenLive h1)⟩
      · rintro ⟨h1, h2, hle⟩
        exact ⟨h1, h2, BC.LftLe.of_constraints_live hsubC hle c.shorter rfl (Γ.frozenLive h1)⟩
  exact { hw with
    frozen := fun hlook => BC.Ty.AllFrozen.mono (fun x hx => hfrz ▸ hx) (hw.frozen hlook)
    forget := fun hc => by
      obtain ⟨τ, hlook, hforg⟩ := hw.forget hc
      exact ⟨τ, hlook, hfrzOnly ▸ hforg⟩ }

private theorem flatMap_set_perm_append {α β : Type} (f : α → List β) (L : List β) :
    ∀ {l : List α} {i : Nat} {x y : α}, l[i]? = some y → (f x).Perm (f y ++ L) →
      ((l.set i x).flatMap f).Perm (l.flatMap f ++ L)
  | [], _, _, _, h, _ => by simp at h
  | a :: l, 0, x, y, h, he => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.flatMap_cons, List.append_assoc]
      refine he.append_right (l.flatMap f) |>.trans ?_
      simp only [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
  | a :: l, i + 1, x, y, h, he => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, List.flatMap_cons, List.append_assoc]
      exact (flatMap_set_perm_append f L h he).append_left (f a)

/-- The value at a mutable place whose BC view is a folded ADT is an LLBCα folded ADT value:
    the hidden loans whose BC view is their content are excluded at a cycle-free path of a
    well-formed value with valid lifetimes. -/
theorem folded_of_mutable_image {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Ty}
    (hwf : v.WellFormed D Δ Γ ∅) (hal : v.AllValidLifetimes Γ)
    (hc : Ω.ClosedCycles) (hnc : PathElem.cycle ∉ π.projs)
    (hr : EnvRead Ω π v) (hto : v.toBC = .adt T αs τs) :
    ∃ n αs' θ₀ υs ηs ζ φ, v = .adt T n false (some (αs', θ₀)) τs υs ηs ζ φ ∧
      αs'.map BC.LftVar.ofOpt = αs := by
  apply Value.toBC_cases hto
  case adt =>
    intro T' n' αs? τs' vs ηs ζ φ he ht
    subst he
    obtain ⟨T_d, -, hcons, -⟩ := hwf
    obtain ⟨⟨αs', θ₀⟩, rfl⟩ : ∃ h, αs? = some h := by
      cases αs? with
      | none => exact absurd (hcons.mpr rfl) Bool.false_ne_true
      | some h => exact ⟨h, rfl⟩
    simp only [Option.map_some, Option.getD_some, BC.Ty.adt.injEq] at ht
    obtain ⟨rfl, hα, rfl⟩ := ht
    exact ⟨n', αs', θ₀, vs, ηs, ζ, φ, rfl, by rw [hα, bind_pure_ofOpt]⟩
  case mutLoanHidden =>
    intro ℓ a₀ a f fs he ht
    exact (hidden_absurd_empty hc hnc hr hwf hal
      (Or.inl ⟨ℓ, a₀, a, f, fs, he, ht.symm⟩)).elim
  case cyclicMutLoanHidden =>
    intro ℓ A a f fs he ht
    exact (hidden_absurd_empty hc hnc hr hwf hal
      (Or.inr (Or.inl ⟨ℓ, A, a, f, fs, he, ht.symm⟩))).elim
  case shrLoanHidden =>
    intro ℓ a inner τ_inner he hinner ht
    subst ht
    exact (hidden_absurd_empty hc hnc hr hwf hal
      (Or.inr (Or.inr ⟨ℓ, a, inner, he, hinner⟩))).elim
  case resLoanHidden =>
    intro ℓ a₀ a p inner b₀ b f fs he ht
    subst he
    have hres : (Value.resLoan false ℓ a₀ a p inner false b₀ b f fs).ReservedImage
        (.adt T αs τs) :=
      ⟨by simpa only [Value.toBC] using ht.symm, trivial⟩
    exact (hres.not_plain hwf hal trivial).elim
  case cyclicResLoanHidden =>
    intro ℓ Α_c b₀ b f fs inner he ht
    subst he
    have hres : (Value.cyclicResLoan false ℓ Α_c b₀ b f fs inner).ReservedImage
        (.adt T αs τs) :=
      ⟨by simpa only [Value.toBC] using ht.symm, trivial⟩
    exact (hres.not_plain hwf hal trivial).elim
  case fnPtr =>
    intro f τs τ_fn τ_fn_0 hv he
    subst hv
    exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
  case var | tuple | mutLoanVisible | mutBorrow | deadMutBorrow | cyclicMutLoanVisible
    | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow
    | deadShrBorrow | resLoanReserved | resLoanVisible | resBorrowReserved
    | resBorrowMutable | activatedResLoan | activatedResBorrow | cyclicResLoanVisible
    | cyclicResBorrow | box | cons | bot | litUntagged | litHidden | litVisible | ifThenElseTrue
    | ifThenElseFalse | variants =>
      intros
      simp only [reduceCtorEq] at *

/-- **BC Reorg-Unfold's place, transferred to LLBCα.** In the namespace `η` of the simulation,
    the BC place of the folded structure is an LLBCα mutable, unfolded, bottom-free path to a
    folded ADT value of the same declaration, with the same lifetime arguments and the type
    arguments pulled back along `η`, at some constructor `n` of the declaration, without fold
    anchor (anchors lie below bottoms, `hidden_wf`), hiding pairwise distinct lifetimes, as many
    as the existential lifetimes of the constructor. -/
theorem unfold_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {p : BC.Place} {π_r : BC.Path} {T : String} {αs : List (Option Lifetime)}
    {τs : List BC.Ty} {T_d : BC.TypeDecl}
    (η : Equiv.Perm SymbolicId) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .mut
      (.adt T (αs.map BC.LftVar.ofOpt) τs) π_r)
    (hT : D.HasTypeDecl T T_d) :
    ∃ (i_l n : Nat) (θ₀ : BC.Ty) (υs : List Value) (ηs : List Lifetime) (φ : Bool),
      n < T_d.constructors.length ∧
      Place Γ Ω p .mut
        (.adt T n false (some (αs, θ₀)) (τs.map (BC.Ty.substSymbolicIds η.symm)) υs ηs none φ)
        ⟨i_l, BC.PathElems.toLLBCA π_r.projs⟩ ∧
      Ω.MutablePath ⟨i_l, BC.PathElems.toLLBCA π_r.projs⟩
        (.adt T n false (some (αs, θ₀)) (τs.map (BC.Ty.substSymbolicIds η.symm)) υs ηs none φ) ∧
      Ω.UnfoldedPath ⟨i_l, BC.PathElems.toLLBCA π_r.projs⟩ ∧
      PathElem.bot ∉ BC.PathElems.toLLBCA π_r.projs ∧ ηs.Nodup ∧
      ηs.length = (T_d.ctorExists n).length := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
  have hcc : Ω.ClosedCycles := hcons ▸ hinv.closedCycles
  obtain ⟨i_r, Pi⟩ := π_r
  obtain ⟨v, i_l, hpl, hto, hval, hu, hm⟩ :=
    access_toBC_mut_supported_of_namespace η.injective hwf hhw hcc hacc
  have htoBC : v.toBC = BC.Ty.adt T (αs.map BC.LftVar.ofOpt)
      (τs.map (BC.Ty.substSymbolicIds η.symm)) := by
    have h := congrArg (BC.Ty.substSymbolicIds η.symm) hto
    rw [Value.toBCWithSymbolicIds] at h
    have hb := substSymbolicIds_perm_symm η.symm v.toBC
    rw [Equiv.symm_symm] at hb
    rw [hb] at h
    rw [h]
    simp only [BC.Ty.substSymbolicIds]
  have hr := place_envRead hpl
  obtain ⟨root, hlook, hrr⟩ : ∃ root, Ω.lookup i_l = some root ∧
      Read root (BC.PathElems.toLLBCA Pi) v := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
  have hvwf := (hwf.bindingsWf (b, root) hmem).mutRead (hm root hlook)
  obtain ⟨n, αs', θ₀, υs, ηs, ζ, φ, rfl, hα⟩ := folded_of_mutable_image hvwf hval hcc
    (BC.PathElems.cycle_not_mem_toLLBCA Pi) hr htoBC
  obtain rfl : αs' = αs :=
    List.map_injective_iff.mpr (fun a b h => BC.LftVar.ofOpt_inj.mp h) hα
  have hbot := BC.PathElems.bot_not_mem_toLLBCA Pi
  obtain ⟨hζ, -⟩ := hrr.anchorsHidden hbot (hhw.2.2.2 _ _ hmem)
  subst hζ
  obtain ⟨T_d', hT', -, -, -, hn, -, hconsF, -⟩ := hvwf
  obtain rfl := hT.unique hT'
  obtain ⟨hlenη, hnd, -⟩ := hconsF rfl
  exact ⟨i_l, n, θ₀, υs, ηs, φ, hn, hpl, hm, hu, hbot, hnd, hlenη⟩

/-! ### The intermediate invariant between the fit and the unfold

`reports/bc3-hcs-design-v17.md`, Revision 25. The fit of policy P before a reveal may kill
mutable borrows strictly inside the folded value at `π` whose initial lifetime is in `γ⃗` or has
a lifetime of `γ⃗` in its anchor chain. Their `frozen_kill_steps` clause is transient: right
after the unfold, such an initial lifetime is revealed (live) or protected, so it is no longer a
subject. `Env.SimInvariantFit` is `sim_inv` with these positions exempt from FKS; the unfold
goes from it to the full `sim_inv` (`unfold_plain_sim_fit`). Proof-side. -/

/-- **The positions exempt from FKS between the fit and the unfold**: strictly below the
    folded value at `π` that hides `γ⃗`, a borrow whose initial lifetime `α₀` is in `γ⃗` or has a
    lifetime of `γ⃗` in its anchor chain (`Env.chain`). The unfold reveals or protects `α₀`. -/
def Env.FitExempt (Ω : Env) (π : Path) (γs : List Lifetime) (π_b : Path) (α₀ : Lifetime) :
    Prop :=
  π_b.pos = π.pos ∧ π.projs <+: π_b.projs ∧ π_b.projs ≠ π.projs ∧
    (α₀ ∈ γs ∨ ∃ γ ∈ γs, γ ∈ Ω.chain α₀)

/-- `frozen_kill_steps` (v1 body) outside the fit-exempt positions (`Env.FitExempt`). -/
def Env.FrozenKillStepsV1Fit (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (π : Path) (γs : List Lifetime) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), ¬ Ω.FitExempt π γs π_b α₀ →
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    (α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) ∧
    (¬ Ω.InsideFoldedHidingChain π_b α₀) →
    (α = none ∨ Ω.InsideFoldedNotHiding π_b α₀ → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p)

/-- The first conjunct of `frozen_kill_steps` (v2 body) outside the fit-exempt positions. -/
def Env.FrozenKillStepsV2Fit (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (π : Path) (γs : List Lifetime) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), ¬ Ω.FitExempt π γs π_b α₀ →
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    (α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) ∧
    (¬ Ω.InsideFoldedHidingChain π_b α₀) →
    (α = none ∨ Ω.InsideFoldedNotHiding π_b α₀ ∨
        (α₀ ∈ Ω.hidden.toFinset ∧ Ω.RevealablePath π_b) →
      HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p)

/-- **`sim_inv` between the fit and the unfold** (`reports/bc3-hcs-design-v17.md` R25.2): the
    FKS-free part of `sim_inv` (`Env.SimInvariantCore`), `hidden_pinned` (both conjuncts), and
    `frozen_kill_steps` (v1, v2) outside the fit-exempt positions of the folded value at `π`
    hiding `γ⃗` (`Env.FitExempt`). Round m17: with `loans_landed` and `promise_landed` (`landed`),
    which the unfold transports; round m98I: their stored outer-frame clauses only
    (`Env.LoansLandedOuter.of_unfold_m98I`, `Env.PromiseLandedOuter.of_unfold_m98I`). Proof-side. -/
structure Env.SimInvariantFit (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (π : Path) (γs : List Lifetime) : Prop where
  core : Env.SimInvariantCore D Δ Γ Ω
  hiddenPinned : Env.HiddenPinned Γ Ω
  hiddenPinned2 : Env.HiddenPinned2W Γ Ω
  fks1 : Env.FrozenKillStepsV1Fit D Δ Γ Ω π γs
  fks2 : Env.FrozenKillStepsV2Fit D Δ Γ Ω π γs
  fksOuter : Env.FksOuter D Δ Γ Ω
  landed : Env.LoansLandedOuter D Γ Ω ∧ Env.PromiseLandedOuter D Γ Ω
  /-- Round m272B: `fks_view_hid` (F‴ₕ) at the fit state, whole (not only outside the fit-exempt
      positions): the fit is a retargeting from a `sim_inv` state
      (`RetargetedBindings.fksViewHidUnprot_of_sim_m221I`); the unfold transports it
      (`unfold_fksViewHidUnprot_m272B`). Proof-side. -/
  fksVH : Env.FksViewHidUnprot_m112D D Δ Γ Ω
  /-- Round m418B: `rb_hidden_eq` at the fit state (a retargeting of a `sim_inv` state keeps it,
      `RetargetedBindings.rbHiddenEq_m418B`). -/
  rbHiddenEq : Env.RbHiddenEq Ω
  /-- `up_wf(Γ, Ω)`. -/
  upWf : Env.UpWf Γ Ω
  /-- Current-frame pinnability at the view (`Env.CurHiddenPinned2V`). -/
  curHiddenPinned2V : Env.CurHiddenPinned2V Γ Ω

/-- `sim_inv` gives its fit form at any position. -/
theorem Env.SimInvariant.toFit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (π : Path) (γs : List Lifetime) :
    Env.SimInvariantFit D Δ Γ Ω π γs := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have h2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω := hcons ▸ hinv.fks2
  refine ⟨hinv.toCore, hcons ▸ hinv.hiddenPinned, hcons ▸ hinv.hiddenPinned2,
    fun π_b ℓ α₀ α τ_p_0 τ_p w _ hp => (hcons ▸ hinv.frozenKillSteps.1 :
      Env.FrozenKillStepsV1 D Δ Γ Ω) π_b ℓ α₀ α τ_p_0 τ_p w hp,
    fun π_b ℓ α₀ α τ_p_0 τ_p w _ hp => h2.1.1 π_b ℓ α₀ α τ_p_0 τ_p w hp, h2.outer,
    ⟨hcons ▸ hinv.loansLandedOuter, hcons ▸ hinv.promiseLandedOuter⟩,
    hcons ▸ hinv.fksViewHidUnprot, hcons ▸ hinv.rbHiddenEq, hcons ▸ hinv.upWf,
    hcons ▸ hinv.curHiddenPinned2V⟩

/-- **`frozen_kill_steps` after the plain unfold**, in `Γ ∪ {γ⃗, ∅}`: the reveal only makes
    positions visible and lifetimes unhidden, so every borrow subject after it was subject
    before, at the same path, in the same extended context. Inside the unfolded value, a borrow
    whose initial lifetime is in `γ⃗` is no longer subject (it is in the current frame); one
    whose initial lifetime is hidden elsewhere was subject before, and a folded value of its
    live-form clause lies strictly below the unfolded one. -/
theorem unfold_frozenKillSteps {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_t : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hf : Env.FrozenKillStepsV1Fit D Δ Γ Ω π γs)
    (hrπ : EnvRead Ω π (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hw : EnvWrite Ω π (.adt T n true none τs υs [] none false) Ω')
    (hvisπ : Ω.VisiblePath π) (hcurπ : ¬ Ω.OutsideCurFrame π)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω'.hidden ∨ a ∈ γs)
    (hγnh : ∀ a ∈ γs, a ∉ Ω'.hidden)
    (hΓ_live : ∀ a, a ∈ Γ_t.live ↔ a ∈ Γ.live ∨ a ∈ γs)
    (hΓ_frz : Γ_t.frozen = Γ.frozen)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ_t Ω'))
    (hnd : Ω.hidden.Nodup) :
    Env.FrozenKillStepsV1 D Δ Γ_t Ω' := by
  have hc : ∀ e, (Value.adt T n false (some (αs, θ₀)) τs υs γs none φ).childAt e =
      (Value.adt T n true none τs υs [] none false).childAt e := by
    intro e
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  have hlen := hw.curFrame_bindings_length
  have hnoext : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  have hvis' : Ω'.VisiblePath π := (hw.visiblePath_iff π hnoext).mpr hvisπ
  have hfrz : Γ_t.frozen = Γ.frozen := hΓ_frz
  have hfU : (γs, none) ∈ Ω.folds := by
    cases hrπ with
    | base hl hrd =>
        obtain ⟨⟨b, root⟩, hget, rfl⟩ := Option.map_eq_some_iff.mp hl
        exact Env.mem_folds_of_mem_bindings (List.mem_of_getElem? hget)
          (Read.folds_subset hrd _ (by simp [Value.folds]))
  have hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors :=
    hw.anchors_iff_of_anchorList hrπ (by simp [Value.anchorList, Value.folds, foldAnchors])
  have hP : Env.prot Γ Ω ⊆ Env.prot Γ_t Ω' :=
    Env.prot_mono_of_anchors (fun x hx => (hΓ_live x).mpr (.inl hx))
      fun p hp => (hA p).mpr hp
  -- the chain members of `α₀` still hidden after the unfold stay chain members: an anchor-pair
  -- target is not among the unanchored fold's `γ⃗`
  have hch : ∀ α₀ η, η ∈ Env.chain Ω α₀ → η ∈ Ω'.hidden → η ∈ Env.chain Ω' α₀ :=
    fun _ _ h hη => Env.chain_of_hidden (fun p hp => (hA p).mpr hp)
      (fun y z hyz hz => ((hmemH z).mp hz).resolve_right fun hγ =>
        Env.not_anchor_target_of_fold_none hnd hfU hγ y hyz) h hη
  rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold⟩
  have hout₀ : Ω'.OutsideCurFrame π_b ↔ Ω.OutsideCurFrame π_b := by
    unfold Env.OutsideCurFrame
    rw [hlen]
  have hcond₀ : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset) := by
    rcases hcond with h | ⟨ho, hn⟩
    · obtain ⟨hh, hnp⟩ := Finset.mem_sdiff.mp h
      exact .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr
        ((hmemH α₀).mpr (.inl (List.mem_toFinset.mp hh))), fun hp => hnp (hP hp)⟩)
    · by_cases hγ : α₀ ∈ γs
      · exact .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr ((hmemH α₀).mpr (.inr hγ)),
          Env.notMem_prot_of_fold_none hnd hfU hγ⟩)
      · refine .inr ⟨hout₀.mp ho, fun hm => hn ?_⟩
        rcases Finset.mem_union.mp hm with h | h
        · exact Finset.mem_union_left _ (hfrz ▸ h)
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
            (((hmemH α₀).mp (List.mem_toFinset.mp h)).resolve_right hγ))
  suffices h : (α = none ∨ Ω'.InsideFoldedNotHiding π_b α₀ →
      HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
      (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p) from
    ⟨fun hα => (h.1 hα).mono hle, fun hα => (h.2 hα).mono (hle.kill _)⟩
  rcases EnvWrite.read_cases hw hr with ⟨hd, hr₀⟩ | ⟨S, hS, hRS⟩ | ⟨S, hπ, -, -, -, -⟩
  · -- disjoint from the unfolded value: transported
    have hqext : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) := fun e S he =>
      hd.1 ⟨by rw [he]; rfl, by
        rw [he]
        exact List.prefix_append _ _⟩
    obtain ⟨hn, hs⟩ := hf π_b ℓ α₀ α τ_p_0 τ_p w (fun hx => hd.1 ⟨hx.1.symm, hx.2.1⟩) ⟨hr₀,
      fun hv => hnv ((hw.visiblePath_iff π_b hqext).mpr hv), hcond₀,
      fun hi => hfold (by
        rcases Env.InsideFoldedHidingChain.iff_exists.mp hi with hi | ⟨η, hc, hi⟩
        · exact (hi.write_disjoint hw hvisπ hd).chain
        · have hi' := hi.write_disjoint hw hvisπ hd
          obtain ⟨π_f, e, S', Tau, n', αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, -, -, hrf, hη⟩ := hi'
          exact Env.InsideFoldedHidingChain.iff_exists.mpr (.inr ⟨η,
            hch α₀ η hc (hrf.hidden_subset η (by simp [Value.hidden, hη])),
            hi.write_disjoint hw hvisπ hd⟩))⟩
    exact ⟨fun hα => hn (hα.imp_right (hw.insideFoldedNotHiding_iff π_b hqext).mp), hs⟩
  · -- inside the unfolded value
    subst hS
    cases S with
    | nil => cases Read.det hRS (.base rfl rfl)
    | cons e S =>
        obtain ⟨υ, hce, hυS⟩ := Read.cons_iff.mp hRS
        cases e with
        | field k =>
            have hk : υs[k]? = some υ := by simpa [Value.childAt] using hce
            have hr₀ : EnvRead Ω (π ++ (.field k :: S)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
              hrπ.append (Read.cons_iff.mpr ⟨υ, by simpa [Value.childAt] using hk, hυS⟩)
            have hnv₀ : ¬ Ω.VisiblePath (π ++ (.field k :: S)) := fun hv => by
              have h := ((hrπ.visiblePath_append (.field k :: S)).mp hv).2
              simp [Value.VisibleAlong] at h
            have hα₀ : α₀ ∈ Ω'.hidden := by
              rcases hcond with h | ⟨ho, -⟩
              · exact List.mem_toFinset.mp (Finset.mem_sdiff.mp h).1
              · exfalso
                apply hcurπ
                unfold Env.OutsideCurFrame at ho ⊢
                rw [hlen] at ho
                exact ho
            have hnoch : ∀ η ∈ γs, η ∉ Env.chain Ω α₀ := by
              intro η hηγ hηc
              have hprot : α₀ ∈ Env.prot Γ_t Ω' := by
                refine Env.mem_prot_of_chain_live hηc
                  ((hΓ_live η).mpr (.inr hηγ))
                  (fun p hp => (hA p).mpr hp) (fun z hz => ?_) hα₀
                obtain ⟨c, hzc, -⟩ := Relation.TransGen.head'_iff.mp hz
                rcases (hmemH z).mp hzc.2 with h | h
                · exact .inl h
                · exact .inr ((hΓ_live z).mpr (.inr h))
              rcases hcond with h | ⟨ho, -⟩
              · exact (Finset.mem_sdiff.mp h).2 hprot
              · apply hcurπ
                unfold Env.OutsideCurFrame at ho ⊢
                rw [hlen] at ho
                exact ho
            /- the position is not fit-exempt: `α₀` is still hidden, so not in `γ⃗`, and a
               lifetime of `γ⃗` in its chain would protect it -/
            have hnex : ¬ Ω.FitExempt π γs (π ++ (.field k :: S)) α₀ := by
              rintro ⟨-, -, -, hm | ⟨η, hηγ, hηc⟩⟩
              · exact hγnh α₀ hm hα₀
              · exact hnoch η hηγ hηc
            have hO6 : ¬ Ω.InsideFoldedHidingChain (π ++ (.field k :: S)) α₀ := by
              intro hi
              obtain ⟨π_f, e, S', Tau, n', αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, hpos, hprojs, hrf,
                hmem⟩ := hi
              rcases Path.split_below_field (π := π) (k := k) (S := S) hpos hprojs with
                ⟨rfl, -, -⟩ | ⟨a, rfl, -⟩ | ⟨c, R, hπ⟩
              · cases EnvRead.det hrf hrπ
                rcases hmem with hm | ⟨η, hηγ, hηc⟩
                · exact hγnh α₀ hm hα₀
                · exact hnoch η hηγ hηc
              · have hrf' := (EnvWrite.read_below_iff hrπ hw hc (by simp)).mp hrf
                refine hfold ⟨π ++ (.field k :: a), e, S', Tau, n', αs₂, τs₂,
                  υs₂, ηs₂, ζ₂, φ₂, rfl, hprojs, hrf', ?_⟩
                rcases hmem with hm | ⟨η, hηs, hηc⟩
                · exact .inl hm
                · exact .inr ⟨η, hηs, hch α₀ η hηc
                    (hrf'.hidden_subset η (by simp [Value.hidden, hηs]))⟩
              · rw [hπ] at hvisπ
                exact (hrf.not_folded_above_visible hvisπ).elim
            obtain ⟨hn, hs⟩ := hf _ ℓ α₀ α τ_p_0 τ_p w hnex ⟨hr₀, hnv₀, hcond₀, hO6⟩
            refine ⟨fun h => hn (h.imp_right fun hin => ?_), hs⟩
            obtain ⟨π_f, k', S'', Tau, n', αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, υ', hpos, hprojs, hvf,
              hrf, hnot, hk', hS''⟩ := hin
            rcases Path.split_below_field (π := π) (k := k) (S := S) hpos hprojs with
              ⟨rfl, -, -⟩ | ⟨a, rfl, -⟩ | ⟨c, R, hπ⟩
            · cases EnvRead.det hrf hw.read_written
            · refine ⟨π ++ (.field k :: a), k', S'', Tau, n', αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, υ', rfl,
                hprojs, ?_, (EnvWrite.read_below_iff hrπ hw hc (by simp)).mpr hrf, hnot, hk',
                hS''⟩
              obtain ⟨hvπ, hvS⟩ := (hw.visiblePathUpToFolded_append (.field k :: a)).mp hvf
              exact (hrπ.visiblePathUpToFolded_append (.field k :: a)).mpr
                ⟨hvπ, by simpa [Value.VisibleAlongUpToFolded] using hvS⟩
            · rw [hπ] at hvis'
              exact (hrf.not_folded_above_visible hvis').elim
        | _ => simp [Value.childAt] at hce
  · -- strictly above the unfolded value, a position is visible
    rw [hπ] at hvis'
    exact absurd ((hr.visiblePath_append S).mp hvis').1 hnv

/-- Round m272B: **`fks_view_hid` (F‴ₕ, `Env.FksViewHidUnprot_m112D`) after the plain unfold**,
    in `Γ ∪ {γ⃗, ∅}`: the twin of `unfold_frozenKillSteps` at the view. A subject of `Ω'` is a
    subject of `Ω` at the same path: the protected set grows (the anchor pairs are kept), a
    position disjoint from the unfolded value keeps its visibility and its exemption, and a borrow
    inside it was not exempt through the unfolded value (its initial lifetime is still hidden, so
    not in `γ⃗`, and a chain member in `γ⃗` would protect it once live,
    `Env.mem_prot_of_chain_live`). So the unfold creates no subject: no fold seal is needed and no
    row `Env.SimKitOpen.fksVA` is read. -/
theorem unfold_fksViewHidUnprot_m272B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_t : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hf : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hrπ : EnvRead Ω π (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hw : EnvWrite Ω π (.adt T n true none τs υs [] none false) Ω')
    (hvisπ : Ω.VisiblePath π)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω'.hidden ∨ a ∈ γs)
    (hγnh : ∀ a ∈ γs, a ∉ Ω'.hidden)
    (hΓ_live : ∀ a, a ∈ Γ_t.live ↔ a ∈ Γ.live ∨ a ∈ γs)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ_t Ω'))
    (hnd : Ω.hidden.Nodup) :
    Env.FksViewHidUnprot_m112D D Δ Γ_t Ω' := by
  have hc : ∀ e, (Value.adt T n false (some (αs, θ₀)) τs υs γs none φ).childAt e =
      (Value.adt T n true none τs υs [] none false).childAt e := by
    intro e
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  have hnoext : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  have hvis' : Ω'.VisiblePath π := (hw.visiblePath_iff π hnoext).mpr hvisπ
  have hfU : (γs, none) ∈ Ω.folds := by
    cases hrπ with
    | base hl hrd =>
        obtain ⟨⟨b, root⟩, hget, rfl⟩ := Option.map_eq_some_iff.mp hl
        exact Env.mem_folds_of_mem_bindings (List.mem_of_getElem? hget)
          (Read.folds_subset hrd _ (by simp [Value.folds]))
  have hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors :=
    hw.anchors_iff_of_anchorList hrπ (by simp [Value.anchorList, Value.folds, foldAnchors])
  have hP : Env.prot Γ Ω ⊆ Env.prot Γ_t Ω' :=
    Env.prot_mono_of_anchors (fun x hx => (hΓ_live x).mpr (.inl hx))
      fun p hp => (hA p).mpr hp
  -- the chain members of `α₀` still hidden after the unfold stay chain members: an anchor-pair
  -- target is not among the unanchored fold's `γ⃗`
  have hch : ∀ α₀ η, η ∈ Env.chain Ω α₀ → η ∈ Ω'.hidden → η ∈ Env.chain Ω' α₀ :=
    fun _ _ h hη => Env.chain_of_hidden (fun p hp => (hA p).mpr hp)
      (fun y z hyz hz => ((hmemH z).mp hz).resolve_right fun hγ =>
        Env.not_anchor_target_of_fold_none hnd hfU hγ y hyz) h hη
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hne hdisj
  suffices h : HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p from h.mono (hle.kill _)
  have hlift : ∀ {β : Lifetime}, β ∈ Ω'.hidden.toFinset →
      β ∉ Env.prot Γ_t Ω' → ¬ Ω'.InsideFoldedHidingChain π_b β →
      β ∈ Ω.hidden.toFinset ∧ β ∉ Env.prot Γ Ω ∧
      (Path.Disjoint π π_b → ¬ Ω.InsideFoldedHidingChain π_b β) ∧
      (∀ (k : Nat) (S : PathElems), π_b = π ++ .field k :: S →
        ¬ Ω.InsideFoldedHidingChain (π ++ .field k :: S) β) := by
    intro β hβ hnp hfold
    have hβ' : β ∈ Ω'.hidden := List.mem_toFinset.mp hβ
    refine ⟨List.mem_toFinset.mpr ((hmemH β).mpr (.inl hβ')), fun hp => hnp (hP hp), ?_, ?_⟩
    · intro hd hi
      refine hfold ?_
      rcases Env.InsideFoldedHidingChain.iff_exists.mp hi with hi | ⟨η, hc, hi⟩
      · exact (hi.write_disjoint hw hvisπ hd).chain
      · have hi' := hi.write_disjoint hw hvisπ hd
        obtain ⟨π_f, e, S', Tau, n', αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, -, -, hrf, hη⟩ := hi'
        exact Env.InsideFoldedHidingChain.iff_exists.mpr (.inr ⟨η,
          hch β η hc (hrf.hidden_subset η (by simp [Value.hidden, hη])),
          hi.write_disjoint hw hvisπ hd⟩)
    · intro k S hπb
      subst hπb
      have hnoch : ∀ η ∈ γs, η ∉ Env.chain Ω β := by
        intro η hηγ hηc
        refine hnp (Env.mem_prot_of_chain_live hηc
          ((hΓ_live η).mpr (.inr hηγ))
          (fun p hp => (hA p).mpr hp) (fun z hz => ?_) hβ')
        obtain ⟨c, hzc, -⟩ := Relation.TransGen.head'_iff.mp hz
        rcases (hmemH z).mp hzc.2 with h | h
        · exact .inl h
        · exact .inr ((hΓ_live z).mpr (.inr h))
      intro hi
      obtain ⟨π_f, e, S', Tau, n', αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, hpos, hprojs, hrf, hmem⟩ := hi
      rcases Path.split_below_field (π := π) (k := k) (S := S) hpos hprojs with
        ⟨rfl, -, -⟩ | ⟨a', rfl, -⟩ | ⟨c, R, hπ⟩
      · cases EnvRead.det hrf hrπ
        rcases hmem with hm | ⟨η, hηγ, hηc⟩
        · exact hγnh β hm hβ'
        · exact hnoch η hηγ hηc
      · have hrf' := (EnvWrite.read_below_iff hrπ hw hc (by simp)).mp hrf
        refine hfold ⟨π ++ (.field k :: a'), e, S', Tau, n', αs₂, τs₂,
          υs₂, ηs₂, ζ₂, φ₂, rfl, hprojs, hrf', ?_⟩
        rcases hmem with hm | ⟨η, hηs, hηc⟩
        · exact .inl hm
        · exact .inr ⟨η, hηs, hch β η hηc
            (hrf'.hidden_subset η (by simp [Value.hidden, hηs]))⟩
      · rw [hπ] at hvisπ
        exact (hrf.not_folded_above_visible hvisπ).elim
  rcases EnvWrite.read_cases hw hr with ⟨hd, hr₀⟩ | ⟨S, hS, hRS⟩ | ⟨S, hπ, -, -, -, -⟩
  · -- disjoint from the unfolded value: transported
    have hqext : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) := fun e S he =>
      hd.1 ⟨by rw [he]; rfl, by
        rw [he]
        exact List.prefix_append _ _⟩
    have hnv₀ : ¬ Ω.VisiblePath π_b := fun hv => hnv ((hw.visiblePath_iff π_b hqext).mpr hv)
    rcases hdisj with ⟨hh, hnp, hfold⟩ | ⟨ha, hnp, hfold⟩
    · obtain ⟨hh₀, hnp₀, hfd, -⟩ := hlift hh hnp hfold
      exact hf π_b ℓ α₀ a τ_p_0 τ_p w hr₀ hnv₀ hne (.inl ⟨hh₀, hnp₀, hfd hd⟩)
    · obtain ⟨ha₀, hnp₀, hfd, -⟩ := hlift ha hnp hfold
      exact hf π_b ℓ α₀ a τ_p_0 τ_p w hr₀ hnv₀ hne (.inr ⟨ha₀, hnp₀, hfd hd⟩)
  · -- inside the unfolded value
    cases S with
    | nil => cases Read.det hRS (.base rfl rfl)
    | cons e S =>
        obtain ⟨υ, hce, hυS⟩ := Read.cons_iff.mp hRS
        cases e with
        | field k =>
            have hk : υs[k]? = some υ := by simpa [Value.childAt] using hce
            have hr₀ : EnvRead Ω (π ++ (.field k :: S)) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
              hrπ.append (Read.cons_iff.mpr ⟨υ, by simpa [Value.childAt] using hk, hυS⟩)
            have hnv₀ : ¬ Ω.VisiblePath (π ++ (.field k :: S)) := fun hv => by
              have h := ((hrπ.visiblePath_append (.field k :: S)).mp hv).2
              simp [Value.VisibleAlong] at h
            rcases hdisj with ⟨hh, hnp, hfold⟩ | ⟨ha, hnp, hfold⟩
            · obtain ⟨hh₀, hnp₀, -, hfd⟩ := hlift hh hnp hfold
              exact hf _ ℓ α₀ a τ_p_0 τ_p w hr₀ hnv₀ hne (.inl ⟨hh₀, hnp₀, hfd k S hS⟩)
            · obtain ⟨ha₀, hnp₀, -, hfd⟩ := hlift ha hnp hfold
              exact hf _ ℓ α₀ a τ_p_0 τ_p w hr₀ hnv₀ hne (.inr ⟨ha₀, hnp₀, hfd k S hS⟩)
        | _ => simp [Value.childAt] at hce
  · -- strictly above the unfolded value, a position is visible
    rw [hπ] at hvis'
    exact absurd ((hr.visiblePath_append S).mp hvis').1 hnv

/-- **`outer_prot_forms` after the plain unfold**, in `Γ ∪ {γ⃗, ∅}`: the unfolded value is in the
    current frame, so an outer subject after it is a source subject at the same path, hidden and
    outside the frozen-reached set (`Env.frz_persist`: the anchor pairs are kept). Its form comes
    from the source's `outer_prot_forms` when protected in the source, from the source's
    `frozen_kill_steps` (fit) otherwise, and transfers along `Γ^Ω ≤ Γ'^Ω'`. -/
theorem unfold_outerProtForms {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_t : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hop : Env.OuterProtForms D Δ Γ Ω) (hf : Env.FrozenKillStepsV1Fit D Δ Γ Ω π γs)
    (hrπ : EnvRead Ω π (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hw : EnvWrite Ω π (.adt T n true none τs υs [] none false) Ω')
    (hvisπ : Ω.VisiblePath π) (hcurπ : ¬ Ω.OutsideCurFrame π)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω'.hidden ∨ a ∈ γs)
    (hΓ_frz : Γ_t.frozen = Γ.frozen)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ_t Ω'))
    (hnd : Ω.hidden.Nodup) :
    Env.OuterProtForms D Δ Γ_t Ω' := by
  have hlen := hw.curFrame_bindings_length
  have hfrz : Γ_t.frozen = Γ.frozen := hΓ_frz
  have hfU : (γs, none) ∈ Ω.folds := by
    cases hrπ with
    | base hl hrd =>
        obtain ⟨⟨b, root⟩, hget, rfl⟩ := Option.map_eq_some_iff.mp hl
        exact Env.mem_folds_of_mem_bindings (List.mem_of_getElem? hget)
          (Read.folds_subset hrd _ (by simp [Value.folds]))
  have hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors :=
    hw.anchors_iff_of_anchorList hrπ (by simp [Value.anchorList, Value.folds, foldAnchors])
  have hch : ∀ α₀ η, η ∈ Env.chain Ω α₀ → η ∈ Ω'.hidden → η ∈ Env.chain Ω' α₀ :=
    fun _ _ h hη => Env.chain_of_hidden (fun p hp => (hA p).mpr hp)
      (fun y z hyz hz => ((hmemH z).mp hz).resolve_right fun hγ =>
        Env.not_anchor_target_of_fold_none hnd hfU hγ y hyz) h hη
  have hF : Env.frz Γ Ω ⊆ Env.frz Γ_t Ω' :=
    Env.frz_persist (by rw [hfrz]) fun a b h _ => (hA (a, b)).mpr h
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hfold ho hnv hh _ hfz
  have ho₀ : Ω.OutsideCurFrame π_b := by
    unfold Env.OutsideCurFrame at ho ⊢
    omega
  have hh₀ : α₀ ∈ Ω.hidden.toFinset :=
    List.mem_toFinset.mpr ((hmemH α₀).mpr (.inl (List.mem_toFinset.mp hh)))
  have hfz₀ : α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω := fun h => hfz (by
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_union_left _ (hfrz ▸ h)
    · exact Finset.mem_union_right _ (hF h))
  rcases EnvWrite.read_cases hw hr with ⟨hd, hr₀⟩ | ⟨S, hS, -⟩ | ⟨S, hπ, -, -, -, -⟩
  · have hqext : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) := fun e S he =>
      hd.1 ⟨by rw [he]; rfl, by
        rw [he]
        exact List.prefix_append _ _⟩
    have hnv₀ : ¬ Ω.VisiblePath π_b := fun hv => hnv ((hw.visiblePath_iff π_b hqext).mpr hv)
    have hnch : ¬ Ω.InsideFoldedHidingChain π_b α₀ := fun hi => hfold (by
      rcases Env.InsideFoldedHidingChain.iff_exists.mp hi with hi | ⟨η, hc, hi⟩
      · exact (hi.write_disjoint hw hvisπ hd).chain
      · have hi' := hi.write_disjoint hw hvisπ hd
        obtain ⟨π_f, e, S', Tau, n', αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, -, -, hrf, hη⟩ := hi'
        exact Env.InsideFoldedHidingChain.iff_exists.mpr (.inr ⟨η,
          hch α₀ η hc (hrf.hidden_subset η (by simp [Value.hidden, hη])),
          hi.write_disjoint hw hvisπ hd⟩))
    by_cases hp : α₀ ∈ Env.prot Γ Ω
    · exact (hop π_b ℓ α₀ τ_p_0 τ_p w hr₀ hnch ho₀ hnv₀ hh₀ hp hfz₀).mono hle
    · have hnex : ¬ Ω.FitExempt π γs π_b α₀ := fun hx => by
        unfold Env.OutsideCurFrame at ho₀ hcurπ
        rw [hx.1] at ho₀
        exact hcurπ ho₀
      exact ((hf π_b ℓ α₀ none τ_p_0 τ_p w hnex
        ⟨hr₀, hnv₀, .inl (Finset.mem_sdiff.mpr ⟨hh₀, hp⟩), hnch⟩).1 (.inl rfl)).mono hle
  · subst hS
    exact absurd ho₀ hcurπ
  · subst hπ
    exact absurd ho₀ hcurπ

/-- **The live half of `outer_prot_forms` after the plain unfold** (F-OUT2, design R27.37 §5; twin
    of `unfold_outerProtForms`): an outer live subject after the unfold is a source subject at the
    same path; its kill-step at `α₀` comes from the source's live half when protected in the
    source, from the kill half of the source's `frozen_kill_steps` clause 1 (fit) otherwise, and
    transfers along `kill(Γ^Ω, α₀) ≤ kill(Γ'^Ω', α₀)`. -/
theorem unfold_outerProtKillForms {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_t : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hop : Env.OuterProtKillForms D Δ Γ Ω) (hf : Env.FrozenKillStepsV1Fit D Δ Γ Ω π γs)
    (hrπ : EnvRead Ω π (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hw : EnvWrite Ω π (.adt T n true none τs υs [] none false) Ω')
    (hvisπ : Ω.VisiblePath π) (hcurπ : ¬ Ω.OutsideCurFrame π)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω'.hidden ∨ a ∈ γs)
    (hΓ_frz : Γ_t.frozen = Γ.frozen)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ_t Ω'))
    (hnd : Ω.hidden.Nodup) :
    Env.OuterProtKillForms D Δ Γ_t Ω' := by
  have hlen := hw.curFrame_bindings_length
  have hfrz : Γ_t.frozen = Γ.frozen := hΓ_frz
  have hfU : (γs, none) ∈ Ω.folds := by
    cases hrπ with
    | base hl hrd =>
        obtain ⟨⟨b, root⟩, hget, rfl⟩ := Option.map_eq_some_iff.mp hl
        exact Env.mem_folds_of_mem_bindings (List.mem_of_getElem? hget)
          (Read.folds_subset hrd _ (by simp [Value.folds]))
  have hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors :=
    hw.anchors_iff_of_anchorList hrπ (by simp [Value.anchorList, Value.folds, foldAnchors])
  have hch : ∀ α₀ η, η ∈ Env.chain Ω α₀ → η ∈ Ω'.hidden → η ∈ Env.chain Ω' α₀ :=
    fun _ _ h hη => Env.chain_of_hidden (fun p hp => (hA p).mpr hp)
      (fun y z hyz hz => ((hmemH z).mp hz).resolve_right fun hγ =>
        Env.not_anchor_target_of_fold_none hnd hfU hγ y hyz) h hη
  have hF : Env.frz Γ Ω ⊆ Env.frz Γ_t Ω' :=
    Env.frz_persist (by rw [hfrz]) fun a b h _ => (hA (a, b)).mpr h
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hfold ho hnv hh _ hfz
  have ho₀ : Ω.OutsideCurFrame π_b := by
    unfold Env.OutsideCurFrame at ho ⊢
    omega
  have hh₀ : α₀ ∈ Ω.hidden.toFinset :=
    List.mem_toFinset.mpr ((hmemH α₀).mpr (.inl (List.mem_toFinset.mp hh)))
  have hfz₀ : α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω := fun h => hfz (by
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_union_left _ (hfrz ▸ h)
    · exact Finset.mem_union_right _ (hF h))
  rcases EnvWrite.read_cases hw hr with ⟨hd, hr₀⟩ | ⟨S, hS, -⟩ | ⟨S, hπ, -, -, -, -⟩
  · have hqext : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) := fun e S he =>
      hd.1 ⟨by rw [he]; rfl, by
        rw [he]
        exact List.prefix_append _ _⟩
    have hnv₀ : ¬ Ω.VisiblePath π_b := fun hv => hnv ((hw.visiblePath_iff π_b hqext).mpr hv)
    have hnch : ¬ Ω.InsideFoldedHidingChain π_b α₀ := fun hi => hfold (by
      rcases Env.InsideFoldedHidingChain.iff_exists.mp hi with hi | ⟨η, hc, hi⟩
      · exact (hi.write_disjoint hw hvisπ hd).chain
      · have hi' := hi.write_disjoint hw hvisπ hd
        obtain ⟨π_f, e, S', Tau, n', αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, -, -, hrf, hη⟩ := hi'
        exact Env.InsideFoldedHidingChain.iff_exists.mpr (.inr ⟨η,
          hch α₀ η hc (hrf.hidden_subset η (by simp [Value.hidden, hη])),
          hi.write_disjoint hw hvisπ hd⟩))
    by_cases hp : α₀ ∈ Env.prot Γ Ω
    · exact (hop π_b ℓ α₀ a τ_p_0 τ_p w hr₀ hnch ho₀ hnv₀ hh₀ hp hfz₀).mono (hle.kill _)
    · have hnex : ¬ Ω.FitExempt π γs π_b α₀ := fun hx => by
        unfold Env.OutsideCurFrame at ho₀ hcurπ
        rw [hx.1] at ho₀
        exact hcurπ ho₀
      exact ((hf π_b ℓ α₀ (some a) τ_p_0 τ_p w hnex
        ⟨hr₀, hnv₀, .inl (Finset.mem_sdiff.mpr ⟨hh₀, hp⟩), hnch⟩).2 (by simp)).mono (hle.kill _)
  · subst hS
    exact absurd ho₀ hcurπ
  · subst hπ
    exact absurd ho₀ hcurπ

/-- **P2-K-H after the plain unfold** (round m287A; port of m283C's kernel-checked
    `unfold_outerProtKillFormsH_m283C`, `reports/bc3-wC-m283.md` fact 2, correction 1), on the
    hypotheses `unfold_outerProtKillForms` takes here, with the source's P2-K-H and F‴ₕ (the fit
    state's `fksVH`): a target subject is a source subject at the same path (the unfold writes in
    the current frame); protected in the source, P2-K-H; unprotected (a revealed chain root), it
    is an F‴ₕ subject (its view is hidden and `≠ α₀`). m281I's `hfzU` is `Env.frz_persist` (the
    anchor pairs are kept), its `hexb` the chain transport through
    `Env.not_anchor_target_of_fold_none`. -/
theorem unfold_outerProtKillFormsH_m287A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_t : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hopH : Env.OuterProtKillFormsH_m281I D Δ Γ Ω) (hF : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hac : Env.AnchorsContained Γ Ω) (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hpmb : Env.PmbAnchorsHidden Γ Ω)
    (hrπ : EnvRead Ω π (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hw : EnvWrite Ω π (.adt T n true none τs υs [] none false) Ω')
    (hcurπ : ¬ Ω.OutsideCurFrame π)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω'.hidden ∨ a ∈ γs)
    (hΓ_live : ∀ a, a ∈ Γ_t.live ↔ a ∈ Γ.live ∨ a ∈ γs)
    (hΓ_frz : Γ_t.frozen = Γ.frozen)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ_t Ω')) :
    Env.OuterProtKillFormsH_m281I D Δ Γ_t Ω' := by
  have hnd : Ω.hidden.Nodup := hhw.1
  have hlen := hw.curFrame_bindings_length
  have hfrz : Γ_t.frozen = Γ.frozen := hΓ_frz
  have hfU : (γs, none) ∈ Ω.folds := by
    cases hrπ with
    | base hl hrd =>
        obtain ⟨⟨b, root⟩, hget, rfl⟩ := Option.map_eq_some_iff.mp hl
        exact Env.mem_folds_of_mem_bindings (List.mem_of_getElem? hget)
          (Read.folds_subset hrd _ (by simp [Value.folds]))
  have hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors :=
    hw.anchors_iff_of_anchorList hrπ (by simp [Value.anchorList, Value.folds, foldAnchors])
  have hF' : Env.frz Γ Ω ⊆ Env.frz Γ_t Ω' :=
    Env.frz_persist (by rw [hfrz]) fun a b h _ => (hA (a, b)).mpr h
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr ho hnv ha hpa' hfz hne
  have ho₀ : Ω.OutsideCurFrame π_b := by
    unfold Env.OutsideCurFrame at ho ⊢
    omega
  have ha₀ : a ∈ Ω.hidden.toFinset :=
    List.mem_toFinset.mpr ((hmemH a).mpr (.inl (List.mem_toFinset.mp ha)))
  have hfz₀ : a ∉ Env.frz Γ Ω := fun h => hfz (hF' h)
  rcases EnvWrite.read_cases hw hr with ⟨hd, hr₀⟩ | ⟨S, hS, -⟩ | ⟨S, hπ, -, -, -, -⟩
  · have hqext : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) := fun e S he =>
      hd.1 ⟨by rw [he]; rfl, by
        rw [he]
        exact List.prefix_append _ _⟩
    have hnv₀ : ¬ Ω.VisiblePath π_b := fun hv => hnv ((hw.visiblePath_iff π_b hqext).mpr hv)
    by_cases hp : a ∈ Env.prot Γ Ω
    · exact HasType.mono (hle.kill _)
        (hopH π_b ℓ α₀ a τ_p_0 τ_p w hr₀ ho₀ hnv₀ ha₀ hp hfz₀ hne)
    · by_cases hc : Ω.InsideFoldedHidingChain π_b a
      · -- `a` became protected via some `γ ∈ γs` (not an anchor target); any outer fold hiding
        -- `{a} ∪ chain a` must therefore be anchored, hence below a `.bot` forget blocker
        obtain ⟨ζ, hζ, ht'⟩ := Env.mem_reach.mp hpa'
        have ht : Relation.TransGen (fun u v => (u, v) ∈ Ω.anchors) ζ a := by
          have conv : ∀ {u}, Relation.TransGen Ω'.AnchorStep ζ u →
              Relation.TransGen (fun x y => (x, y) ∈ Ω.anchors) ζ u := by
            intro u h
            induction h with
            | single h => exact .single ((hA _).mp h.1)
            | tail _ h ih => exact ih.tail ((hA _).mp h.1)
          exact conv ht'
        have hζγ : ζ ∈ γs := by
          rcases (hΓ_live ζ).mp hζ with hζΓ | hζγ
          · exfalso
            have ht₀ : Relation.TransGen Ω.AnchorStep ζ a := by
              have conv : ∀ {u}, Relation.TransGen (fun x y => (x, y) ∈ Ω.anchors) ζ u →
                  Relation.TransGen Ω.AnchorStep ζ u := by
                intro u h
                induction h with
                | single h => exact .single ⟨h, Env.mem_hidden_of_mem_anchors h⟩
                | tail _ h ih => exact ih.tail ⟨h, Env.mem_hidden_of_mem_anchors h⟩
              exact conv ht
            exact hp (Env.mem_reach.mpr ⟨ζ, hζΓ, ht₀⟩)
          · exact hζγ
        obtain ⟨π_f, e, S, Tf, nf, αsf, τsf, υsf, ηs, ζf, φf, hpos, hprojs, hrf, hmem⟩ := hc
        have hanc_f : ∃ z, ζf = some z := by
          cases ζf with
          | some z => exact ⟨z, rfl⟩
          | none =>
              exfalso
              have hfF : (ηs, none) ∈ Ω.folds := EnvRead.mem_folds hrf
              have hno_in : ∀ {x}, x ∈ ηs → ∀ u, (u, x) ∉ Ω.anchors := fun hx u hu =>
                Env.not_anchor_target_of_fold_none hnd hfF hx u hu
              rcases hmem with haη | ⟨η, hη, hηc⟩
              · obtain ⟨u, -, hua⟩ := Relation.TransGen.tail'_iff.mp ht
                exact hno_in haη u hua
              · have hηt : Relation.ReflTransGen (fun u v => (u, v) ∈ Ω.anchors) η a := by
                  have conv : ∀ {u}, Relation.TransGen (Env.ChainStep Ω) η u →
                      Relation.ReflTransGen (fun x y => (x, y) ∈ Ω.anchors) η u := by
                    intro u h
                    induction h with
                    | single h => exact .single h.1
                    | tail _ h ih => exact ih.tail h.1
                  exact conv (Env.mem_chain.mp hηc)
                rcases transGen_det_m279I (R := fun u v => (u, v) ∈ Ω.anchors)
                    (fun _ _ _ h₁ h₂ => Env.anchor_unique hnd h₁ h₂) hηt ht with
                  hζη | hηζ
                · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hζη with rfl | hζη'
                  · obtain ⟨bf, rf, hbf, hrdf⟩ := EnvRead.iff_bindings.mp hrf
                    obtain ⟨bπ, rπ, hbπ, hrdπ⟩ := EnvRead.iff_bindings.mp hrπ
                    have hpeq := Env.hidden_pos_unique_m279I hnd hbf hbπ
                      (hrdf.adt_hidden_m279I hη) (hrdπ.adt_hidden_m279I hζγ)
                    rw [hpos] at hpeq
                    unfold Env.OutsideCurFrame at ho₀ hcurπ
                    rw [hpeq] at ho₀
                    exact hcurπ ho₀
                  · obtain ⟨u, -, huη⟩ := Relation.TransGen.tail'_iff.mp hζη'
                    exact hno_in hη u huη
                · obtain ⟨u, -, huζ⟩ := Relation.TransGen.tail'_iff.mp hηζ
                  exact Env.not_anchor_target_of_fold_none hnd hfU hζγ u huζ
        obtain ⟨z, rfl⟩ := hanc_f
        obtain ⟨b, root, hget, hrr⟩ := EnvRead.iff_bindings.mp hr₀
        obtain ⟨bf, rf, hgetf, hrdf⟩ := EnvRead.iff_bindings.mp hrf
        rw [hpos, hget] at hgetf
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hgetf)
        have hbotf : PathElem.bot ∈ π_f.projs :=
          hhw.bot_mem_of_anchored_m279I (List.mem_of_getElem? hget) hrdf
        have hbotb : PathElem.bot ∈ π_b.projs := by
          rw [hprojs]
          exact List.mem_append_left _ hbotf
        exact HasType.mono (hle.kill _)
          (Env.killStep_forgetBlocked_view_m279I hwf hhw hac hvf hpmb hget hrr
            (.inr ⟨a, rfl, List.mem_toFinset.mp ha₀⟩)
            (Value.forgetBlockedAlong_of_bot_mem_m279I hrr hbotb))
      · exact HasType.mono (hle.kill _)
          (hF π_b ℓ α₀ a τ_p_0 τ_p w hr₀ hnv₀ hne (.inr ⟨ha₀, hp, hc⟩))
  · subst hS
    exact absurd ho₀ hcurπ
  · subst hπ
    exact absurd ho₀ hcurπ

section P2KUnfold

open Classical

/-- `TransGen` along a weaker relation. -/
theorem Env.transGen_mono_unf {α : Type} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α}
    (hab : Relation.TransGen r a b) : Relation.TransGen p a b := by
  induction hab with
  | single h1 => exact .single (h _ _ h1)
  | tail _ h2 ih => exact .tail ih (h _ _ h2)

/-- Root uniqueness, generalised (`reports/bc3-inv-p2unf.md` §2): two lifetimes that are not anchor
    targets and reach `η` along anchor pairs are equal (hidden lifetimes are in one fold each). -/
theorem Env.anchorRoot_unique_of_notTarget {Ω : Env} (hnd : Ω.hidden.Nodup) {r r' η : Lifetime}
    (hr : ∀ z, (z, r) ∉ Ω.anchors) (hr' : ∀ z, (z, r') ∉ Ω.anchors)
    (h : Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) r η)
    (h' : Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) r' η) : r = r' := by
  induction h generalizing r' with
  | single hab =>
      cases h' with
      | single hab' => exact Env.anchor_unique hnd hab hab'
      | tail hx hxb =>
          obtain rfl := Env.anchor_unique hnd hab hxb
          obtain ⟨c, -, hc⟩ := Relation.TransGen.tail'_iff.mp hx
          exact absurd hc (hr _)
  | tail hab hbc ih =>
      cases h' with
      | single hab' =>
          obtain rfl := Env.anchor_unique hnd hbc hab'
          obtain ⟨c, -, hc⟩ := Relation.TransGen.tail'_iff.mp hab
          exact absurd hc (hr' _)
      | tail hx hxb =>
          obtain rfl := Env.anchor_unique hnd hbc hxb
          exact ih hr' hx

/-- **P2-K (P2-K-W) after the plain unfold**: every target member is a source member at the same
    path; a member whose view is not revealed is a source subject of P2-K-W (`hsrc`); one whose
    view `a ∈ γs` is revealed had `a ∈ Ω.hidden \ Env.prot Γ Ω`, `a ≠ α₀`, and
    `¬ Ω.InsideFoldedHidingChain π_b a` (since `π_b` is in an outer frame while `π` is in the
    current frame and `Env.chain Ω a = ∅`), so disjunct 2 of F‴ₕ (`hF`) gives its kill-step
    directly without any upward-constraint restriction. -/
theorem unfold_fksViewKillProtW_m279I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_t : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hsrc : Env.FksViewKillProt D Δ Γ Ω)
    (hF : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hnd : Ω.hidden.Nodup)
    (hrπ : EnvRead Ω π (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hw : EnvWrite Ω π (.adt T n true none τs υs [] none false) Ω')
    (hcurπ : ¬ Ω.OutsideCurFrame π)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω'.hidden ∨ a ∈ γs)
    (hγnh : ∀ a ∈ γs, a ∉ Ω'.hidden)
    (hΓ_frz : Γ_t.frozen = Γ.frozen)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ_t Ω')) :
    Env.FksViewKillProt D Δ Γ_t Ω' := by
  have hlen := hw.curFrame_bindings_length
  have hfrz : Γ_t.frozen = Γ.frozen := hΓ_frz
  have hfU : (γs, none) ∈ Ω.folds := by
    cases hrπ with
    | base hl hrd =>
        obtain ⟨⟨b, root⟩, hget, rfl⟩ := Option.map_eq_some_iff.mp hl
        exact Env.mem_folds_of_mem_bindings (List.mem_of_getElem? hget)
          (Read.folds_subset hrd _ (by simp [Value.folds]))
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv ho hh ha hf
  have ho₀ : Ω.OutsideCurFrame π_b := by
    unfold Env.OutsideCurFrame at ho ⊢
    omega
  rcases EnvWrite.read_cases hw hr with ⟨hd, hr₀⟩ | ⟨S, hS, -⟩ | ⟨S, hπ, -, -, -, -⟩
  · have hqext : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) := fun e S he =>
      hd.1 ⟨by rw [he]; rfl, by
        rw [he]
        exact List.prefix_append _ _⟩
    have hnv₀ : ¬ Ω.VisiblePath π_b := fun hv => hnv ((hw.visiblePath_iff π_b hqext).mpr hv)
    have hα₀' : α₀ ∈ Ω'.hidden := List.mem_toFinset.mp hh
    have hα₀H : α₀ ∈ Ω.hidden := (hmemH α₀).mpr (.inl hα₀')
    have ha' : a ∉ Ω'.hidden := fun h => ha (List.mem_toFinset.mpr h)
    by_cases haγ : a ∈ γs
    · have haH : a ∈ Ω.hidden := (hmemH a).mpr (.inr haγ)
      have hne : a ≠ α₀ := fun h => hγnh a haγ (h ▸ hα₀')
      have hnp : a ∉ Env.prot Γ Ω := Env.notMem_prot_of_fold_none hnd hfU haγ
      have hnch : ¬ Ω.InsideFoldedHidingChain π_b a := by
        intro hi
        rcases Env.InsideFoldedHidingChain.iff_exists.mp hi with hi | ⟨η, hc, -⟩
        · obtain ⟨π_f, e, S, Tau, n', αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, hpos', -, hrf, hmem⟩ := hi
          obtain ⟨bf, rf, hbf, hrdf⟩ := EnvRead.iff_bindings.mp hrf
          obtain ⟨bπ, rπ, hbπ, hrdπ⟩ := EnvRead.iff_bindings.mp hrπ
          have hpeq := Env.hidden_pos_unique hnd hbf hbπ
            (hrdf.hidden_subset a (by simp [Value.hidden, hmem]))
            (hrdπ.hidden_subset a (by simp [Value.hidden, haγ]))
          rw [hpos'] at hpeq
          unfold Env.OutsideCurFrame at ho₀ hcurπ
          rw [hpeq] at ho₀
          exact hcurπ ho₀
        · rw [Env.chain_eq_empty_of_fold_none hnd hfU haγ] at hc
          simp at hc
      exact (hF π_b ℓ α₀ a τ_p_0 τ_p w hr₀ hnv₀ hne
        (.inr ⟨List.mem_toFinset.mpr haH, hnp, hnch⟩)).mono (hle.kill _)
    · have haH : a ∉ Ω.hidden.toFinset := fun h =>
        ((hmemH a).mp (List.mem_toFinset.mp h)).elim ha' haγ
      exact (hsrc π_b ℓ α₀ a τ_p_0 τ_p w hr₀ hnv₀ ho₀ (List.mem_toFinset.mpr hα₀H) haH
        (hfrz ▸ hf)).mono (hle.kill _)
  · subst hS
    exact absurd ho₀ hcurπ
  · subst hπ
    exact absurd ho₀ hcurπ

end P2KUnfold

/-- **Headers persist at Reorg-Unfold**. A dead mutable borrow strictly inside the folded value
    unfolded at the visible place `π` that has a BC header before the unfold has one after it. A
    `visible` header before is impossible (the position is inside a folded value) and a fold above
    `π` contradicts its visibility; the field header of the unfolded fold becomes the borrow's own
    `visible` header (the constructor application's fields are visible), and the field header of an
    inner fold stays (the unfold keeps the fields, and visibility up to folded values crosses both
    nodes alike). -/
private theorem unfold_header_persist {D : BC.DeclCtx} {Ω Ω' : Env} {π : Path} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hr : EnvRead Ω π (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hw : EnvWrite Ω π (.adt T n true none τs υs [] none false) Ω') (hvis : Ω.VisiblePath π)
    {S : PathElems} (hS : S ≠ []) {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hmb : EnvRead Ω (π ++ S) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) {β : Option Lifetime}
    {P C : BC.Ty} (hh : Ω.BCHeaderAt D (π ++ S) β P C) :
    ∃ β' P' C', Ω'.BCHeaderAt D (π ++ S) β' P' C' := by
  obtain ⟨xn, root, hget, hvroot⟩ := hvis
  have hl₀ : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  cases hw with
  | @base r₀ root' hl hwr hΩ' =>
  subst hΩ'
  rw [hl₀] at hl
  cases hl
  have hrd : Read root π.projs (.adt T n false (some (αs, θ₀)) τs υs γs none φ) := by
    cases hr with
    | base hl' hrd =>
        rw [hl₀] at hl'
        cases hl'
        exact hrd
  have hget' : (Ω.update π.pos root').bindings[π.pos]? = some (.named xn, root') := by
    rw [Env.bindings_update Ω π.pos root' hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  have hl' : (Ω.update π.pos root').lookup π.pos = some root' := by simp [Env.lookup, hget']
  have hrd' : Read root' π.projs (.adt T n true none τs υs [] none false) := hwr.readback
  have hnoext : ∀ e S, π.projs ≠ π.projs ++ e :: S := fun e S h => by
    simpa using congrArg List.length h
  have hvroot' : root'.VisibleAlong π.projs := (hwr.visibleAlong_iff π.projs hnoext).mpr hvroot
  -- the children of the unfolded node are those of the fold
  have hch : ∀ e, (Value.adt T n false (some (αs, θ₀)) τs υs γs none φ).childAt e =
      (Value.adt T n true none τs υs [] none false).childAt e := by
    intro e
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  have hrdS : ∀ {A : PathElems} {x : Value}, A ≠ [] →
      Read (.adt T n false (some (αs, θ₀)) τs υs γs none φ) A x →
      Read (.adt T n true none τs υs [] none false) A x := by
    intro A x hA hx
    cases A with
    | nil => exact absurd rfl hA
    | cons e A =>
        obtain ⟨c, hce, hrc⟩ := Read.cons_iff.mp hx
        exact Read.cons_iff.mpr ⟨c, (hch e).symm.trans hce, hrc⟩
  cases hh with
  | visible hvb _ _ =>
      exfalso
      obtain ⟨b₀, u, hgu, hvu⟩ := hvb
      simp only [Path.append_pos, hget, Option.some.injEq, Prod.mk.injEq] at hgu
      obtain ⟨rfl, rfl⟩ := hgu
      have hfv := ((hrd.visibleAlong_append S).mp hvu).2
      cases S with
      | nil => exact hS rfl
      | cons e S => simp [Value.visibleAlong_cons, Value.visibleChildAt] at hfv
  | @folded π_f k R T' n' αs' θ₀' τs' vs ηs φ' u T_d τf hpos hprojs hvf hrf hk hvR hT hτf hst =>
      obtain ⟨pf, qf⟩ := π_f
      have hfpos : pf = π.pos := by simpa using hpos.symm
      subst hfpos
      obtain ⟨b₀, w₀, hgw, hvw⟩ := hvf
      simp only [hget, Option.some.injEq, Prod.mk.injEq] at hgw
      obtain ⟨rfl, rfl⟩ := hgw
      have hrf₀ : Read root qf (.adt T' n' false (some (αs', θ₀')) τs' vs ηs none φ') := by
        cases hrf with
        | base hl' hrd₀ =>
            rw [hl₀] at hl'
            cases hl'
            exact hrd₀
      obtain ⟨a', hπf, hSa⟩ : ∃ a', qf = π.projs ++ a' ∧ S = a' ++ .field k :: R.toLLBCA := by
        rcases List.append_eq_append_iff.mp hprojs with ⟨a', h₁, h₂⟩ | ⟨c', h₁, h₂⟩
        · exact ⟨a', h₁, h₂⟩
        · cases c' with
          | nil => exact ⟨[], by simpa using h₁.symm, by simpa using h₂.symm⟩
          | cons e c'' =>
              exfalso
              simp only [List.cons_append, List.cons.injEq] at h₂
              obtain ⟨rfl, -⟩ := h₂
              rw [h₁] at hvroot
              have hfv := ((hrf₀.visibleAlong_append _).mp hvroot).2
              simp [Value.visibleAlong_cons, Value.visibleChildAt] at hfv
      subst hSa hπf
      cases a' with
      | nil =>
          -- the field header of the unfolded fold: the position is visible after the unfold
          obtain ⟨x, hx, hxr⟩ := EnvRead.split (pos := π.pos) (π₀ := π.projs)
            (π₁ := .field k :: R.toLLBCA) hmb
          have hxe := EnvRead.det hx hr
          subst hxe
          rw [List.append_nil] at hrf₀
          have hfe := Read.det hrf₀ hrd
          simp only [Value.adt.injEq] at hfe
          obtain ⟨-, -, -, -, -, hvsυ, -, -, -⟩ := hfe
          rw [hvsυ] at hk
          have hvS : (Value.adt T n true none τs υs [] none false).VisibleAlong
              (.field k :: R.toLLBCA) := by
            obtain ⟨c, hce, hrc⟩ := Read.cons_iff.mp hxr
            simp only [Value.childAt] at hce
            rw [Value.visibleAlong_cons]
            refine ⟨c, by simpa [Value.visibleChildAt] using hce, ?_⟩
            rw [hk] at hce
            cases hce
            exact hvR
          have hrM : Read root' (π.projs ++ (.field k :: R.toLLBCA))
              (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) :=
            hrd'.append (hrdS (A := .field k :: R.toLLBCA) (by simp) hxr)
          refine ⟨none, τ_p, w.toBC, Env.BCHeaderAt.of_visible_mutBorrow (ℓ := ℓ) (α₀ := α₀)
            (τ_p_0 := τ_p_0)
            ⟨.named xn, root', hget', by
              simpa using (hrd'.visibleAlong_append _).mpr ⟨hvroot', hvS⟩⟩
            (.base hl' (by simpa using hrM))⟩
      | cons e a'' =>
          -- the field header of an inner fold, still visible up to folded values
          have hsplit := (hrd.visibleAlongUpToFolded_append (e :: a'')).mp hvw
          obtain ⟨x, hx, hxr⟩ := EnvRead.split (pos := π.pos) (π₀ := π.projs) (π₁ := e :: a'') hrf
          have hxe := EnvRead.det hx hr
          subst hxe
          refine ⟨β, P, C, .folded (π_f := ⟨π.pos, π.projs ++ e :: a''⟩) rfl (by simp)
            ⟨.named xn, root', hget', ?_⟩ (.base hl' (hrd'.append (hrdS (by simp) hxr)))
            hk hvR hT hτf hst⟩
          refine (hrd'.visibleAlongUpToFolded_append (e :: a'')).mpr
            ⟨(hwr.visibleAlongUpToFolded_iff π.projs hnoext).mpr hsplit.1, ?_⟩
          have h₂ := hsplit.2
          rw [Value.visibleAlongUpToFolded_cons] at h₂ ⊢
          obtain ⟨c, hce, hrc⟩ := h₂
          refine ⟨c, ?_, hrc⟩
          cases e with
          | field i => simpa [Value.upToFoldedChildAt] using hce
          | var | deref | loan | cycle | bot | ifThenElse =>
              simp [Value.upToFoldedChildAt] at hce

/-- **`loans_landed` across the plain unfold** of a current-frame binding `i` into `Γ ∪ {γ⃗, ∅}`:
    every other binding is unchanged and keeps its landing (a hiding-chain witness survives: the
    lifetimes it uses are hidden by folds of that binding, which `γ⃗`, hidden only by `K`, are not);
    the unfolded binding is the residue `Env.UnfoldBindingLanded`. -/
theorem Env.LoansLanded.of_unfold {D : BC.DeclCtx} {Γ Γ_t : BC.LftCtx} {γs : List Lifetime}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root root' : Value}
    (h : Env.LoansLanded D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hi : i < Ω.curFrame.bindings.length)
    (hnd : Ω.hidden.Nodup) (hfU : (γs, none) ∈ Ω.folds)
    (hA : ∀ p, p ∈ (Ω.update i root').anchors ↔ p ∈ Ω.anchors)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ (Ω.update i root').hidden ∨ a ∈ γs)
    (hΓ_frz : Γ_t.frozen = Γ.frozen)
    (hres : Env.UnfoldBindingLanded D (Ω.update i root') i) :
    Env.LoansLanded D Γ_t (Ω.update i root') := by
  have hbind := Env.bindings_update Ω i root' hget
  have hcur := Env.curFrame_bindings_length_update Ω i root'
  have hfz : Γ_t.frozen = Γ.frozen := hΓ_frz
  intro j x r P α₀ hb hl hc
  by_cases hji : j = i
  · subst hji
    refine hres x r P α₀ hb hl ?_
    rcases hc with hc | ⟨hj, -⟩
    · exact hc
    · omega
  · have hb₀ : Ω.bindings[j]? = some (.named x, r) := by
      rwa [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    have hc₀ : α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen) := by
      rcases hc with hc | ⟨hj, hf⟩
      · exact .inl ((hmemH α₀).mpr (.inl hc))
      · exact .inr ⟨hcur ▸ hj, hfz ▸ hf⟩
    have hl' : (Ω.update i root').lookup j = some r := by simp [Env.lookup, hb]
    rcases h j x r P α₀ hb₀ hl hc₀ with
      hL | hL | hL | ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩
    · exact .inl hL
    · exact .inr (.inl hL)
    · exact .inr (.inr (.inl hL))
    · refine .inr (.inr (.inr ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, ?_⟩))
      rcases hη with hη | ⟨η, hm, hch⟩
      · exact .inl hη
      · refine .inr ⟨η, hm, ?_⟩
        have hηH : η ∈ (Ω.update i root').hidden :=
          EnvRead.hidden_subset (π := ⟨j, Q⟩) (.base hl' hrQ) η (by simp [Value.hidden, hm])
        exact Env.chain_of_hidden (fun p hp => (hA p).mpr hp)
          (fun y z hyz hz => ((hmemH z).mp hz).resolve_right fun hγ =>
            Env.not_anchor_target_of_fold_none hnd hfU hγ y hyz) hch hηH


/-- **`promise_landed` across the plain unfold** of a current-frame binding `i` into
    `Γ ∪ {γ⃗, ∅}`: every other binding is unchanged and keeps its promises (a revealed lifetime was
    hidden by `K`; a hiding-chain witness survives as in `Env.LoansLanded.of_unfold`); the unfolded
    binding is the residue `Env.UnfoldBindingPromiseLanded`. -/
theorem Env.PromiseLandedInv.of_unfold {D : BC.DeclCtx} {Γ Γ_t : BC.LftCtx} {γs : List Lifetime}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root root' : Value}
    (h : Env.PromiseLandedInv D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root))
    (hnd : Ω.hidden.Nodup) (hfU : (γs, none) ∈ Ω.folds)
    (hA : ∀ p, p ∈ (Ω.update i root').anchors ↔ p ∈ Ω.anchors)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ (Ω.update i root').hidden ∨ a ∈ γs)
    (hΓ_live : ∀ a, a ∈ Γ_t.live ↔ a ∈ Γ.live ∨ a ∈ γs)
    (hΓ_frz : Γ_t.frozen = Γ.frozen)
    (hres : Env.UnfoldBindingPromiseLanded D Γ_t (Ω.update i root') i) :
    Env.PromiseLandedInv D Γ_t (Ω.update i root') := by
  have hbind := Env.bindings_update Ω i root' hget
  have hcur := Env.curFrame_bindings_length_update Ω i root'
  have hfz : Γ_t.frozen = Γ.frozen := hΓ_frz
  have hH : ∀ a, a ∈ (Ω.update i root').hidden → a ∈ Ω.hidden :=
    fun a ha => (hmemH a).mpr (.inl ha)
  have hlive : ∀ a, a ∈ Γ_t.live → a ∈ Γ.live ∨ a ∈ Ω.hidden := fun a ha =>
    ((hΓ_live a).mp ha).imp id fun hγ => (hmemH a).mpr (.inr hγ)
  intro j x r S ℓ α₀ α τ_p_0 τ_p w X a hb hr hsub hexp hl hc
  by_cases hji : j = i
  · subst hji
    exact hres x r S ℓ α₀ α τ_p_0 τ_p w X a hb hr hsub hexp hl hc
  have hb₀ : Ω.bindings[j]? = some (.named x, r) := by
    rwa [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
  have hsub₀ : Env.PromiseSubject Γ Ω j α₀ α := by
    rcases hsub with (hh | ⟨c, hc, hch⟩) | ⟨hj, (⟨hl0, hf⟩ | ⟨c, hc, hlc, hf⟩)⟩
    · exact .inl (.inl (hH _ hh))
    · exact .inl (.inr ⟨c, hc, hH _ hch⟩)
    · rcases hlive _ hl0 with hl0 | hh
      · exact .inr ⟨hcur ▸ hj, .inl ⟨hl0, hfz ▸ hf⟩⟩
      · exact .inl (.inl hh)
    · rcases hlive _ hlc with hlc | hh
      · exact .inr ⟨hcur ▸ hj, .inr ⟨c, hc, hlc, hfz ▸ hf⟩⟩
      · exact .inl (.inr ⟨c, hc, hh⟩)
  have hc₀ : a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ a ∉ Γ.frozen) := by
    rcases hc with hc | ⟨hj, hf⟩
    · exact .inl (hH _ hc)
    · exact .inr ⟨hcur ▸ hj, hfz ▸ hf⟩
  have hl' : (Ω.update i root').lookup j = some r := by simp [Env.lookup, hb]
  rcases h j x r S ℓ α₀ α τ_p_0 τ_p w X a hb₀ hr hsub₀ hexp hl hc₀ with
    hL | hL | hL | hL | ⟨Q, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩
  · exact .inl hL
  · exact .inr (.inl hL)
  · exact .inr (.inr (.inl hL))
  · exact .inr (.inr (.inr (.inl hL)))
  · refine .inr (.inr (.inr (.inr ⟨Q, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, ?_⟩)))
    rcases hη with hη | ⟨η, hm, hch⟩
    · exact .inl hη
    · refine .inr ⟨η, hm, ?_⟩
      have hηH : η ∈ (Ω.update i root').hidden :=
        EnvRead.hidden_subset (π := ⟨j, Q⟩) (.base hl' hrQ) η (by simp [Value.hidden, hm])
      exact Env.chain_of_hidden (fun p hp => (hA p).mpr hp)
        (fun y z hyz hz => ((hmemH z).mp hz).resolve_right fun hγ =>
          Env.not_anchor_target_of_fold_none hnd hfU hγ y hyz) hch hηH

/-- **The stored `loans_landed` across the plain unfold** of a current-frame binding `i` into
    `Γ ∪ {γ⃗, ∅}` (round m98I; the outer half of `Env.LoansLanded.of_unfold`: the unfolded binding is
    in the current frame, so no residue is owed). -/
theorem Env.LoansLandedOuter.of_unfold_m98I {D : BC.DeclCtx} {Γ Γ_t : BC.LftCtx} {γs : List Lifetime}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root root' : Value}
    (h : Env.LoansLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hi : i < Ω.curFrame.bindings.length)
    (hnd : Ω.hidden.Nodup) (hfU : (γs, none) ∈ Ω.folds)
    (hA : ∀ p, p ∈ (Ω.update i root').anchors ↔ p ∈ Ω.anchors)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ (Ω.update i root').hidden ∨ a ∈ γs)
    (hΓ_frz : Γ_t.frozen = Γ.frozen) :
    Env.LoansLandedOuter D Γ_t (Ω.update i root') := by
  have hbind := Env.bindings_update Ω i root' hget
  have hcur := Env.curFrame_bindings_length_update Ω i root'
  have hfz : Γ_t.frozen = Γ.frozen := hΓ_frz
  intro j x r P α₀ hb hl hle hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hji : j ≠ i := fun he => by omega
  have hb₀ : Ω.bindings[j]? = some (.named x, r) := by
    rwa [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
  have hc₀ : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen := by
    rcases hc with hc | hf
    · exact .inl ((hmemH α₀).mpr (.inl hc))
    · exact .inr (hfz ▸ hf)
  have hl' : (Ω.update i root').lookup j = some r := by simp [Env.lookup, hb]
  rcases h j x r P α₀ hb₀ hl hle₀ hc₀ with
    hL | hL | hL | ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩
  · exact .inl hL
  · exact .inr (.inl hL)
  · exact .inr (.inr (.inl hL))
  · refine .inr (.inr (.inr ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, ?_⟩))
    rcases hη with hη | ⟨η, hm, hch⟩
    · exact .inl hη
    · refine .inr ⟨η, hm, ?_⟩
      have hηH : η ∈ (Ω.update i root').hidden :=
        EnvRead.hidden_subset (π := ⟨j, Q⟩) (.base hl' hrQ) η (by simp [Value.hidden, hm])
      exact Env.chain_of_hidden (fun p hp => (hA p).mpr hp)
        (fun y z hyz hz => ((hmemH z).mp hz).resolve_right fun hγ =>
          Env.not_anchor_target_of_fold_none hnd hfU hγ y hyz) hch hηH

/-- **The stored `promise_landed` across the plain unfold** of a current-frame binding `i` into
    `Γ ∪ {γ⃗, ∅}` (round m98I; the outer half of `Env.PromiseLandedInv.of_unfold`). -/
theorem Env.PromiseLandedOuter.of_unfold_m98I {D : BC.DeclCtx} {Γ Γ_t : BC.LftCtx}
    {γs : List Lifetime} {Ω : Env} {i : Nat} {b : BC.Binder} {root root' : Value}
    (h : Env.PromiseLandedOuter D Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hi : i < Ω.curFrame.bindings.length)
    (hnd : Ω.hidden.Nodup) (hfU : (γs, none) ∈ Ω.folds)
    (hA : ∀ p, p ∈ (Ω.update i root').anchors ↔ p ∈ Ω.anchors)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ (Ω.update i root').hidden ∨ a ∈ γs)
    (hΓ_live : ∀ a, a ∈ Γ_t.live ↔ a ∈ Γ.live ∨ a ∈ γs)
    (hΓ_frz : Γ_t.frozen = Γ.frozen) :
    Env.PromiseLandedOuter D Γ_t (Ω.update i root') := by
  have hbind := Env.bindings_update Ω i root' hget
  have hcur := Env.curFrame_bindings_length_update Ω i root'
  have hfz : Γ_t.frozen = Γ.frozen := hΓ_frz
  have hH : ∀ a, a ∈ (Ω.update i root').hidden → a ∈ Ω.hidden :=
    fun a ha => (hmemH a).mpr (.inl ha)
  have hlive : ∀ a, a ∈ Γ_t.live → a ∈ Γ.live ∨ a ∈ Ω.hidden := fun a ha =>
    ((hΓ_live a).mp ha).imp id fun hγ => (hmemH a).mpr (.inr hγ)
  intro j x r S ℓ α₀ α τ_p_0 τ_p w X a hb hr hle hsub hexp hl hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hji : j ≠ i := fun he => by omega
  have hb₀ : Ω.bindings[j]? = some (.named x, r) := by
    rwa [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
  have hsub₀ : Env.PromiseSubject Γ Ω j α₀ α := by
    rcases hsub with (hh | ⟨c, hc, hch⟩) | ⟨hj, (⟨hl0, hf⟩ | ⟨c, hc, hlc, hf⟩)⟩
    · exact .inl (.inl (hH _ hh))
    · exact .inl (.inr ⟨c, hc, hH _ hch⟩)
    · rcases hlive _ hl0 with hl0 | hh
      · exact .inr ⟨hcur ▸ hj, .inl ⟨hl0, hfz ▸ hf⟩⟩
      · exact .inl (.inl hh)
    · rcases hlive _ hlc with hlc | hh
      · exact .inr ⟨hcur ▸ hj, .inr ⟨c, hc, hlc, hfz ▸ hf⟩⟩
      · exact .inl (.inr ⟨c, hc, hh⟩)
  have hc₀ : a ∈ Ω.hidden ∨ a ∉ Γ.frozen := by
    rcases hc with hc | hf
    · exact .inl (hH _ hc)
    · exact .inr (hfz ▸ hf)
  have hl' : (Ω.update i root').lookup j = some r := by simp [Env.lookup, hb]
  rcases h j x r S ℓ α₀ α τ_p_0 τ_p w X a hb₀ hr hle₀ hsub₀ hexp hl hc₀ with
    hL | hL | hL | hL | ⟨Q, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩
  · exact .inl hL
  · exact .inr (.inl hL)
  · exact .inr (.inr (.inl hL))
  · exact .inr (.inr (.inr (.inl hL)))
  · refine .inr (.inr (.inr (.inr ⟨Q, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, ?_⟩)))
    rcases hη with hη | ⟨η, hm, hch⟩
    · exact .inl hη
    · refine .inr ⟨η, hm, ?_⟩
      have hηH : η ∈ (Ω.update i root').hidden :=
        EnvRead.hidden_subset (π := ⟨j, Q⟩) (.base hl' hrQ) η (by simp [Value.hidden, hm])
      exact Env.chain_of_hidden (fun p hp => (hA p).mpr hp)
        (fun y z hyz hz => ((hmemH z).mp hz).resolve_right fun hγ =>
          Env.not_anchor_target_of_fold_none hnd hfU hγ y hyz) hch hηH

private theorem envRead_withUp_iff {Ω : Env} {U' : Finset BC.LftConstraint} {π : Path} {v : Value} :
    EnvRead (Ω.withUp U') π v ↔ EnvRead Ω π v :=
  ⟨fun h => by cases h with | base hl hrd => exact .base hl hrd,
   fun h => by cases h with | base hl hrd => exact .base hl hrd⟩

private theorem insideFoldedHidingChain_withUp_iff {Ω : Env} {U' : Finset BC.LftConstraint}
    {π : Path} {a : Lifetime} :
    (Ω.withUp U').InsideFoldedHidingChain π a ↔ Ω.InsideFoldedHidingChain π a := by
  constructor
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hp, hpr, hrf, hm⟩
    exact ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hp, hpr, envRead_withUp_iff.mp hrf, hm⟩
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hp, hpr, hrf, hm⟩
    exact ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hp, hpr, envRead_withUp_iff.mpr hrf, hm⟩

private theorem insideFoldedNotHiding_withUp_iff {Ω : Env} {U' : Finset BC.LftConstraint}
    {π : Path} {a : Lifetime} :
    (Ω.withUp U').InsideFoldedNotHiding π a ↔ Ω.InsideFoldedNotHiding π a := by
  constructor
  · rintro ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hp, hpr, hv, hrf, hna, hk, hvs⟩
    exact ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hp, hpr, hv, envRead_withUp_iff.mp hrf,
      hna, hk, hvs⟩
  · rintro ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hp, hpr, hv, hrf, hna, hk, hvs⟩
    exact ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hp, hpr, hv, envRead_withUp_iff.mpr hrf,
      hna, hk, hvs⟩

private theorem borrowDep_withUp_iff {Ω : Env} {U' : Finset BC.LftConstraint}
    {a b : LoanId} {k : Nat} : BorrowDep (Ω.withUp U') a b k → BorrowDep Ω a b k := by
  intro h
  induction h with
  | single hd =>
      cases hd with
      | borrow hr hb hread hmb hn => exact .single (.borrow (envRead_withUp_iff.mp hr) hb hread hmb hn)
      | loan hr hb hread hml hn => exact .single (.loan (envRead_withUp_iff.mp hr) hb hread hml hn)
  | trans hn _ _ ih₁ ih₂ => exact .trans hn ih₁ ih₂

private theorem Env.WellFormedAndLive.withUp_of_hctx_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {U' : Finset BC.LftConstraint}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hctx : Env.hctx Γ (Ω.withUp U') = Env.hctx Γ Ω) :
    Env.WellFormedAndLive D Δ Γ (Ω.withUp U') where
  declsWf := hwf.declsWf
  tyVarsWf := hwf.tyVarsWf
  bindingsWf := fun q hq => by rw [hctx]; exact hwf.bindingsWf q hq
  mlToMbH := fun hx => by
    obtain ⟨π_b, b₀, b, p₀, p, c, hb, hrel⟩ := hwf.mlToMbH (envRead_withUp_iff.mp hx)
    refine ⟨π_b, b₀, b, p₀, p, c, ?_, by rw [hctx]; exact hrel⟩
    rcases hb with hb | ⟨τ_c, hb⟩
    · exact .inl (envRead_withUp_iff.mpr hb)
    · exact .inr ⟨τ_c, envRead_withUp_iff.mpr hb⟩
  mbToMlH := fun hx => by
    obtain ⟨π_l, vis, b₀, b, f, fs, hl, hrel⟩ := hwf.mbToMlH (envRead_withUp_iff.mp hx)
    exact ⟨π_l, vis, b₀, b, f, fs, envRead_withUp_iff.mpr hl, by rw [hctx]; exact hrel⟩
  cmlToCmbH := fun hx => by
    obtain ⟨π_b, b, p₀, p, c₀, c, v, hb, hty⟩ := hwf.cmlToCmbH (envRead_withUp_iff.mp hx)
    exact ⟨π_b, b, p₀, p, c₀, c, v, envRead_withUp_iff.mpr hb, by rw [hctx]; exact hty⟩
  cmbToCmlH := fun hx => by
    obtain ⟨π_l, vis, a, f, fs, hl, hty⟩ := hwf.cmbToCmlH (envRead_withUp_iff.mp hx)
    exact ⟨π_l, vis, a, f, fs, envRead_withUp_iff.mpr hl, by rw [hctx]; exact hty⟩
  rlToRbH := fun hx => by
    obtain ⟨π_b, res', a', b', p', f₀', f', fs', hb, hp, hf⟩ := hwf.rlToRbH (envRead_withUp_iff.mp hx)
    exact ⟨π_b, res', a', b', p', f₀', f', fs', envRead_withUp_iff.mpr hb,
      by rw [hctx]; exact hp, by rw [hctx]; exact hf⟩
  rbToRlH := fun hx => by
    obtain ⟨π_l, res', vis, a', b', p', f', fs', c, hl, hp, hf⟩ :=
      hwf.rbToRlH (envRead_withUp_iff.mp hx)
    exact ⟨π_l, res', vis, a', b', p', f', fs', c, envRead_withUp_iff.mpr hl,
      by rw [hctx]; exact hp, by rw [hctx]; exact hf⟩
  crlToCrbH := fun hx => by
    obtain ⟨π_b, b', f₀', f', p, fs', hb, hty, hf⟩ := hwf.crlToCrbH (envRead_withUp_iff.mp hx)
    exact ⟨π_b, b', f₀', f', p, fs', envRead_withUp_iff.mpr hb,
      by rw [hctx]; exact hty, by rw [hctx]; exact hf⟩
  crbToCrlH := fun hx => by
    obtain ⟨π_l, vis, b', f', fs', c, hl, hty, hf⟩ := hwf.crbToCrlH (envRead_withUp_iff.mp hx)
    exact ⟨π_l, vis, b', f', fs', c, envRead_withUp_iff.mpr hl,
      by rw [hctx]; exact hty, by rw [hctx]; exact hf⟩
  loanUnique := fun hx hx' hi hi' =>
    hwf.loanUnique (envRead_withUp_iff.mp hx) (envRead_withUp_iff.mp hx') hi hi'
  borrowUnique := fun hx hx' hi hi' =>
    hwf.borrowUnique (envRead_withUp_iff.mp hx) (envRead_withUp_iff.mp hx') hi hi'
  sbToSlH := fun hx => by
    obtain ⟨π_l, vis, β, v_l, hl, hle, hsub⟩ := hwf.sbToSlH (envRead_withUp_iff.mp hx)
    exact ⟨π_l, vis, β, v_l, envRead_withUp_iff.mpr hl,
      by rw [hctx]; exact hle, by rw [hctx]; exact hsub⟩
  symbolicAgreement := fun hx hx' =>
    hwf.symbolicAgreement (envRead_withUp_iff.mp hx) (envRead_withUp_iff.mp hx')
  symbolicConditionalAgreement := fun hx hx' =>
    hwf.symbolicConditionalAgreement (envRead_withUp_iff.mp hx) (envRead_withUp_iff.mp hx')
  conditionalAgreement := fun hx hx' =>
    hwf.conditionalAgreement (envRead_withUp_iff.mp hx) (envRead_withUp_iff.mp hx')
  allLive := fun q hq => by rw [hctx]; exact hwf.allLive q hq

private theorem trackedUnexposed_withUp {D : BC.DeclCtx} {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {U' : Finset BC.LftConstraint}
    (h : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ (Ω.withUp U') := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
  cases k with
  | zero => exact h 0 π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
  | succ k =>
      have hout : (Ω.withUp U').outFrames = Ω.outFrames := rfl
      simp only [Function.iterate_succ_apply, hout] at ho hb
      exact h (k + 1) π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr

/-- **LLBCα Reorg-Unfold with identity renaming keeps `sim_inv`** in `extendUp Γ γs U` with
    `Ω'.withUp (Ω.upConstraints \ U)`, where `U = Ω.upConstraints.filter (·.shorter ∈ γs.toFinset)`.
    The hidden extension `Env.hctx (extendUp Γ γs U) (Ω'.withUp (Ω.upConstraints \ U))` equals
    `Env.hctx Γ Ω` (`extendUp_hctx_eq`), and `Env.UpHidShortcut Γ Ω` discharges `Env.UpWf.unfold`'s
    reachability obligation without any upward-constraint avoidance assumption. -/
theorem unfold_plain_sim_fit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {π : Path} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty}
    {τs : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hinv : Env.SimInvariantFit D Δ Γ Ω π γs)
    (hp : Place Γ Ω p .mut (.adt T n false (some (αs, θ₀)) τs υs γs none φ) π)
    (hm : Ω.MutablePath π (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hu : Ω.UnfoldedPath π) (hn : PathElem.bot ∉ π.projs)
    (hw : EnvWrite Ω π (.adt T n true none τs υs [] none false) Ω')
    (hυlft : ∀ υ ∈ υs, ∀ a ∈ υ.toBC.lifetimes, a ∈ Ω.hidden → a ∈ γs)
    (hυinit : ∀ υ ∈ υs, ∀ a ∈ υ.initLfts, a ∈ Ω.hidden →
      a ∈ γs ∨ a ∈ Env.prot (Γ.extend γs []) Ω)
    (hk : Env.SimKitB D Δ Γ Ω)
    (hdo : Env.OuterProtForms D Δ Γ Ω)
    (hdoK : Env.OuterProtKillForms D Δ Γ Ω)
    (hdoV : Env.FksViewKillProt D Δ Γ Ω)
    (hdoH : Env.OuterProtKillFormsH_m281I D Δ Γ Ω)
    (hou : Env.MembersUnexposed_m210C D (Γ.extend γs []) Ω')
    /- round m354A: `outer_nf_syn` at the source (the fit state's frames below the current one
       are the full `sim_inv` state's) -/
    (hnf₀ : Env.OuterNFSyn_m349I Γ Ω)
    /- round m367B: `outer_mb_syn` at the source (likewise) -/
    (hmb₀ : Env.OuterMbSyn_m353I Γ Ω)
    /- round m418B: `rb_hidden_eq` at the source (likewise) -/
    (hrb₀ : Env.RbHiddenEq Ω)
    (hupHid : Env.UpHidShortcut Γ Ω)
    (hup_υ : ∀ c ∈ Ω.upConstraints \ (Ω.upConstraints.filter fun c => c.shorter ∈ γs.toFinset),
      ∀ β, BC.LftLe Γ (some c.longer) (some β) → ∀ υ ∈ υs, β ∉ υ.toBC.lifetimes) :
    Env.SimInvariant D Δ
      (extendUp Γ γs (Ω.upConstraints.filter fun c => c.shorter ∈ γs.toFinset)) []
      (Ω'.withUp (Ω.upConstraints \ Ω.upConstraints.filter fun c => c.shorter ∈ γs.toFinset)) := by
  let U := Ω.upConstraints.filter fun c => c.shorter ∈ γs.toFinset
  let Γ_u := extendUp Γ γs U
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hhw : Env.HiddenWf Γ Ω := hinv.core.hiddenWf
  have hup₀ : Env.UpWf Γ Ω := hinv.upWf
  have hcc : Ω.ClosedCycles := hinv.core.closedCycles
  have hpos := hp.findVarPos_of_closed hcc
  have hr : EnvRead Ω π (.adt T n false (some (αs, θ₀)) τs υs γs none φ) := by
    cases hp with
    | base hf hl hi => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) hi rfl
  obtain ⟨root, hl, hrd⟩ : ∃ root, Ω.lookup π.pos = some root ∧
      Read root π.projs (.adt T n false (some (αs, θ₀)) τs υs γs none φ) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hmr := hm root hl
  have hur := hu root hl
  obtain ⟨⟨b, root₀⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at he
  subst he
  have hb : b = .named p.var := Env.binder_of_findVarPos hpos hget
  subst hb
  have hc : ∀ e, (Value.adt T n false (some (αs, θ₀)) τs υs γs none φ).childAt e =
      (Value.adt T n true none τs υs [] none false).childAt e := by
    intro e
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  have hγh : ∀ a ∈ γs, a ∈ Ω.hidden := fun a ha =>
    hr.hidden_subset a (by simp [Value.hidden, ha])
  obtain ⟨root', hwr, hΩ'⟩ : ∃ root', Write root₀ π.projs
      (.adt T n true none τs υs [] none false) root' ∧ Ω' = Ω.update π.pos root' := by
    cases hw with
    | base hl' hwr hΩ' =>
        rw [hl] at hl'
        cases hl'
        exact ⟨_, hwr, hΩ'⟩
  subst hΩ'
  let Ω_u := (Ω.update π.pos root').withUp (Ω.upConstraints \ U)
  have hbind : (Ω.update π.pos root').bindings =
      Ω.bindings.set π.pos (.named p.var, root') := Env.bindings_update Ω π.pos root' hget
  have hperm : Ω.hidden.Perm ((Ω.update π.pos root').hidden ++ γs) := by
    obtain ⟨r, hrr, hp'⟩ := hwr.hidden_perm
    have hre := hrr.det hrd
    subst hre
    have hroot : root₀.hidden.Perm (root'.hidden ++ γs) := by
      simp only [Value.hidden, List.nil_append] at hp'
      have h' : (root₀.hidden ++ Values.hidden υs).Perm
          ((root'.hidden ++ γs) ++ Values.hidden υs) := by
        simpa only [List.append_assoc] using hp'.symm
      exact List.perm_append_right_iff _ |>.mp h'
    have hget' : (Ω.bindings.set π.pos (BC.Binder.named p.var, root'))[π.pos]? =
        some (.named p.var, root') := by
      have hlt : π.pos < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
      simp [hlt]
    have h := flatMap_set_perm_append (fun q : BC.Binder × Value => q.2.hidden) γs
      (x := (BC.Binder.named p.var, root₀)) hget' hroot
    obtain ⟨hlt, hge⟩ := List.getElem?_eq_some_iff.mp hget
    rw [List.set_set, ← hge, List.set_getElem_self] at h
    rw [Env.hidden, Env.hidden, hbind]
    exact h
  have hnd : Ω.hidden.Nodup := hhw.1
  have hnd' := (hperm.nodup_iff.mp hnd)
  have hγnh : ∀ a ∈ γs, a ∉ (Ω.update π.pos root').hidden := fun a ha ha' =>
    List.disjoint_of_nodup_append hnd' ha' ha
  have hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ (Ω.update π.pos root').hidden ∨ a ∈ γs := by
    intro a
    rw [hperm.mem_iff, List.mem_append]
  have hU_valid : ∀ c ∈ U, c.shorter ∈ γs.toFinset ∧ c.longer ∈ Γ.live := fun c hc => by
    obtain ⟨hcΩ, hcs⟩ := Finset.mem_filter.mp hc
    exact ⟨hcs, (hup₀.1 c hcΩ).2⟩
  have hΓu_live_eq : Γ_u.live = Γ.live ∪ γs.toFinset := extendUp_live hU_valid
  have hΓu_live : ∀ a, a ∈ Γ_u.live ↔ a ∈ Γ.live ∨ a ∈ γs := fun a => by
    rw [hΓu_live_eq, Finset.mem_union, List.mem_toFinset]
  have hΓu_frz : Γ_u.frozen = Γ.frozen := extendUp_frozen hU_valid
  have hγnl : ∀ a ∈ γs, a ∉ Γ.live := by
    intro a ha hl'
    have : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (hγh a ha), BC.LftCtx.live_sub_lifetimes _ a hl'⟩
    rw [hhw.2.1] at this
    simp at this
  have hfU : (γs, none) ∈ Ω.folds :=
    Env.mem_folds_of_mem_bindings (List.mem_of_getElem? hget)
      (Read.folds_subset hrd _ (by simp [Value.folds]))
  have hA' : ∀ q, q ∈ (Ω.update π.pos root').anchors ↔ q ∈ Ω.anchors :=
    hw.anchors_iff_of_anchorList hr (by simp [Value.anchorList, Value.folds, foldAnchors])
  have hctx_eq : Env.hctx Γ_u Ω_u = Env.hctx Γ Ω :=
    extendUp_hctx_eq hhw hup₀ hfU hmemH hA'
  have hctx_raw : Env.hctx Γ_u (Ω.update π.pos root') = Env.hctx Γ_u Ω_u :=
    extendUp_hctx_withUp_eq hγnh (Env.upConstraints_update ..)
  have hW : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ_u Ω_u) := hctx_eq ▸ BC.Ctx.Le.refl _
  have hW_raw : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ_u (Ω.update π.pos root')) :=
    hctx_raw ▸ hW
  -- the written node
  have hold := (hwf.bindingsWf (_, root₀) (List.mem_of_getElem? hget)).mutRead hmr
  have hnew := Value.WellFormed.unfoldNode hD hold
  have hshape : (Value.adt T n true none τs υs [] none false).toBC.shape =
      (Value.adt T n false (some (αs, θ₀)) τs υs γs none φ).toBC.shape := by
    simp only [Value.toBC, BC.Ty.shape]
  have hval : (Value.adt T n true none τs υs [] none false).AllValidLifetimes
      (Γ.extend Ω.hidden []) := by
    have hov := hwf.allLive_of_envRead hr
    exact ⟨Or.inl rfl, hov.2.2.2.2⟩
  have htyΓ₀ : TyVarCtx.WellFormed D Δ Γ_u :=
    TyVarCtx.WellFormed.extendUp_of hU_valid hγnl hwf.tyVarsWf
  have hanch : ∀ q ∈ Ω.anchors, q ∈ (Ω.update π.pos root').anchors :=
    fun q hq => (hA' q).mpr hq
  have hlive' : ∀ a, a ∈ Γ_u.live ∨ a ∈ (Ω.update π.pos root').hidden ↔
      a ∈ Γ.live ∨ a ∈ Ω.hidden := fun a => by
    rw [hΓu_live, hmemH]; tauto
  have hfrγ : Γ.frozen ⊆ Γ_u.frozen := fun a ha => hΓu_frz.symm ▸ ha
  have hwf_raw : Env.WellFormedAndLive D Δ Γ_u (Ω.update π.pos root') :=
    hwf.writeAdt hl hmr hur hn hw hc ⟨_, _, _, _, _, _, _, _, _, rfl⟩
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ hW_raw hlive' hfrγ hanch htyΓ₀ hnew hshape hval
  have hwf' : Env.WellFormedAndLive D Δ Γ_u Ω_u :=
    hwf_raw.withUp_of_hctx_eq hctx_raw.symm
  have hmemb {b : BC.Binder} {w : Value} (h : (b, w) ∈ (Ω.update π.pos root').bindings) :
      (b, w) ∈ Ω.bindings ∨ (b = .named p.var ∧ w = root') := by
    rw [hbind] at h
    rcases List.mem_or_eq_of_mem_set h with h | h
    · exact .inl h
    · simp only [Prod.mk.injEq] at h
      exact .inr h
  have hdrop : Env.AnonDroppable D Δ (Env.hctx Γ_u Ω_u) Ω_u := by
    intro b w hw' hb
    rcases hmemb hw' with hw' | ⟨rfl, _⟩
    · exact (hinv.core.core.anonDroppable hw' hb).mono hW fun η _ h => by
        rw [Env.hctx_live_mem_iff] at h ⊢; exact (hlive' η).mpr h
    · cases hb
  have hout : Env.OuterFrozen Γ_u Ω_u :=
    (Env.OuterFramesFrozen.write_place (hcons ▸ hinv.core.core.outerFrozen.stored) hp hcc
      hw).toOuterFrozen (by rw [hctx_raw, hctx_eq])
  have houtA : Env.OuterAnchStoredP_m155I Γ_u Ω_u :=
    (Env.OuterAnchAtP_m160A.write_place (hcons ▸ hinv.core.core.outerAnch.stored) hp hcc
      hw).toStored (by rw [hctx_raw, hctx_eq])
  have hcc' : Ω_u.ClosedCycles := by
    apply Env.ClosedCycles.of_roots
    intro i v hlv
    by_cases hi : i = π.pos
    · subst hi
      rw [show Ω_u.lookup π.pos = (Ω.update π.pos root').lookup π.pos from rfl,
        Env.lookup_update_self hl] at hlv
      cases hlv
      exact (hcc.root hl).write_sameShape hrd hwr rfl hc
    · rw [show Ω_u.lookup i = (Ω.update π.pos root').lookup i from rfl,
        Env.lookup_update_ne (Ne.symm hi)] at hlv
      exact hcc.root hlv
  have hbd : Ω_u.BorrowDepAcyclic := by
    have hbound : Ω.BorrowBound (fun a b => BorrowDep Ω a b 0) := Env.borrowBound_self Ω
    have hnewb : (Value.adt T n true none τs υs [] none false).BorrowBound
        (fun a b => BorrowDep Ω a b 0) := by
      simpa only [Value.BorrowBound] using Env.BorrowBound.read hbound hr
    have hzero : ∀ ℓ', (Value.adt T n false (some (αs, θ₀)) τs υs γs none φ).ZeroBound
        (fun a b => BorrowDep Ω a b 0) ℓ' →
        (Value.adt T n true none τs υs [] none false).ZeroBound
          (fun a b => BorrowDep Ω a b 0) ℓ' := by
      intro ℓ' hz
      simpa only [Value.ZeroBound, Value.zeroLoans] using hz
    intro ℓ' k hd
    exact Env.BorrowBound.acyclic_of_origin (Env.BorrowBound.write hbound hw hr hzero hnewb)
      hinv.core.borrowDepAcyclic (borrowDep_withUp_iff hd)
  have hhw' : Env.HiddenWf Γ_u Ω_u := by
    refine ⟨hnd'.sublist (List.sublist_append_left _ _), ?_, ?_, ?_⟩
    · apply Finset.eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨haH, haK⟩ := Finset.mem_inter.mp ha
      have haH' := List.mem_toFinset.mp haH
      rcases (hΓu_live a).mp (BC.LftCtx.lifetimes_sub_live _ a haK) with haΓ | haγ
      · have : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ((hmemH a).mpr (.inl haH')),
            BC.LftCtx.live_sub_lifetimes _ a haΓ⟩
        rw [hhw.2.1] at this
        simp at this
      · exact hγnh a haγ haH'
    · intro x w hm'
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨haH, haL⟩ := Finset.mem_inter.mp ha
      have haH' := List.mem_toFinset.mp haH
      have haΩ : a ∈ Ω.hidden := (hmemH a).mpr (.inl haH')
      have hnot {w₀ : Value} (hm₀ : (BC.Binder.named x, w₀) ∈ Ω.bindings)
          (ha₀ : a ∈ w₀.toBC.lifetimes) : False := by
        have : a ∈ Ω.hidden.toFinset ∩ w₀.toBC.lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr haΩ, ha₀⟩
        rw [hhw.2.2.1 x w₀ hm₀] at this
        simp at this
      rcases hmemb hm' with hm' | ⟨hx, rfl⟩
      · exact hnot hm' haL
      · injection hx with hx
        subst hx
        rcases Finset.mem_union.mp (hwr.toBC_lifetimes_subset haL) with ha₀ | ha₀
        · exact hnot (List.mem_of_getElem? hget) ha₀
        · simp only [Value.toBC, BC.Ty.lifetimes] at ha₀
          obtain ⟨τ, hτ, haτ⟩ := (mem_foldl_union_lifetimes.mp ha₀).resolve_left (by simp)
          obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hτ
          exact hγnh a (hυlft υ hυ a haτ haΩ) haH'
    · intro b w hm'
      rcases hmemb hm' with hm' | ⟨_, rfl⟩
      · exact hhw.2.2.2 b w hm'
      · have hroot := hhw.2.2.2 _ _ (List.mem_of_getElem? hget)
        have hov := hrd.anchorsHidden hn hroot
        exact hwr.anchorsHidden ⟨rfl, hov.2⟩ hroot
  have hprot_eq : Env.prot Γ_u Ω = Env.prot (Γ.extend γs []) Ω := by
    have hlive_eq : Γ_u.live = (Γ.extend γs []).live := by
      ext a; rw [hΓu_live, BC.LftCtx.extend_nil_live]
    simp only [Env.prot, hlive_eq]
  have hpin' : Ω_u.HiddenPinned Γ_u := by
    have hpin₀ : Ω.HiddenPinned Γ := hinv.hiddenPinned
    have hP : Env.prot Γ_u Ω ⊆ Env.prot Γ_u Ω_u :=
      Env.prot_mono_of_anchors (fun _ h => h) fun q hq => (hA' q).mpr hq
    intro x w hm' a ha
    refine hP ?_
    obtain ⟨haH, haI⟩ := Finset.mem_inter.mp ha
    have haH' := List.mem_toFinset.mp haH
    have haΩ : a ∈ Ω.hidden := (hmemH a).mpr (.inl haH')
    have hyes {w₀ : Value} (hm₀ : (BC.Binder.named x, w₀) ∈ Ω.bindings)
        (ha₀ : a ∈ w₀.initLfts) : a ∈ Env.prot Γ_u Ω :=
      Env.prot_mono Ω (fun _ h => (hΓu_live _).mpr (.inl h))
        (hpin₀ x w₀ hm₀ (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr haΩ, ha₀⟩))
    rcases hmemb hm' with hm' | ⟨hx, rfl⟩
    · exact hyes hm' haI
    · injection hx with hx
      subst hx
      rcases Finset.mem_union.mp (hwr.initLfts_subset_new haI) with ha₀ | ha₀
      · exact hyes (List.mem_of_getElem? hget) ha₀
      · simp only [Value.initLfts] at ha₀
        obtain ⟨υ, hυ, haυ⟩ := Values.mem_initLfts.mp ha₀
        rw [hprot_eq]
        exact (hυinit υ hυ a haυ haΩ).resolve_left fun h => hγnh a h haH'
  have hlinks' : Env.PinnedLinks D Δ Γ_u Ω_u := by
    have hlinks₀ : Env.PinnedLinks D Δ Γ Ω := hinv.core.pinnedLinks
    unfold Env.PinnedLinks at hlinks₀ ⊢
    intro π_b ℓ' a₀ β_c p₀ p' t c hx
    have hx_raw := envRead_withUp_iff.mp hx
    have hx₀ : EnvRead Ω π_b (.pinnedMutBorrow ℓ' a₀ β_c p₀ p' t c) := by
      rcases EnvWrite.keep_read_back hl hmr hw hc hx_raw with ⟨_, he⟩ | hx' | ⟨e, S, y, _, _, _, hwy, hy⟩
      · cases he
      · exact hx'
      · rw [hwy.mutableSpineHead_eq (by simp)] at hy
        simp [Value.mutableSpineHead] at hy
    obtain ⟨π_l, vis, a_l, f, fs, hml, hle, hty₀⟩ := hlinks₀ π_b ℓ' a₀ β_c p₀ p' t c hx₀
    refine ⟨π_l, vis, a_l, f, fs, envRead_withUp_iff.mpr ?_, hle.mono hW, hty₀.mono hW⟩
    rcases EnvWrite.keep_read_fwd hl hmr hw hc hml with ⟨_, he⟩ | hml' | ⟨e, S, y, _, _, _, _, hy⟩
    · cases he
    · exact hml'
    · simp [Value.mutableSpineHead] at hy
  have hcurπ : ¬ Ω.OutsideCurFrame π := by
    have hlt := Env.lt_curFrame_length_of_findVarPos hpos
    unfold Env.OutsideCurFrame
    omega
  have hfks_raw : Env.FrozenKillStepsV1 D Δ Γ_u (Ω.update π.pos root') :=
    unfold_frozenKillSteps hinv.fks1 hr hw
      (Env.visiblePath_of_mutable hpos hm hu hn) hcurπ hmemH hγnh hΓu_live hΓu_frz hW_raw hnd
  have hfks : Env.FrozenKillStepsV1 D Δ Γ_u Ω_u := by
    rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr', hnv', hcond', hfold'⟩
    have h1 := hfks_raw π_b ℓ α₀ α τ_p_0 τ_p w
      ⟨envRead_withUp_iff.mp hr', hnv', hcond',
        fun hi => hfold' (insideFoldedHidingChain_withUp_iff.mpr hi)⟩
    rw [← hctx_raw]
    exact ⟨fun hα => h1.1 (hα.imp_right insideFoldedNotHiding_withUp_iff.mp), h1.2⟩
  have hp2' : Env.HiddenPinned2 Γ_u Ω_u := by
    have hp2_ext : Env.HiddenPinned2 (Γ.extend γs []) (Ω.update π.pos root') :=
      (show Env.HiddenPinned2 Γ Ω from hinv.hiddenPinned2.real).unfold hr hw hc
        (fun H h => by simpa [Value.PinBlocks, Value.ownHidden, Value.foldInfo] using h)
        (fun _ _ _ _ _ _ h => by cases h) hA' hmemH hγnh
        (fun _ _ h hη => Env.chain_of_hidden (fun q hq => (hA' q).mpr hq)
          (fun y z hyz hz => ((hmemH z).mp hz).resolve_right fun hγ =>
            Env.not_anchor_target_of_fold_none hnd hfU hγ y hyz) h hη)
    have hprot_u : Env.prot (Γ.extend γs []) (Ω.update π.pos root') = Env.prot Γ_u Ω_u := by
      have hlive_eq : (Γ.extend γs []).live = Γ_u.live := by
        ext a; rw [BC.LftCtx.extend_nil_live, hΓu_live]
      simp only [Env.prot, hlive_eq]; rfl
    intro π_b ℓ α₀ α τ_p_0 τ_p w hr' hpin' hα₀
    rw [← hprot_u]
    exact hp2_ext π_b ℓ α₀ α τ_p_0 τ_p w (envRead_withUp_iff.mp hr') hpin' hα₀
  have hfks2 : Env.FrozenKillStepsHeld2 D Δ Γ_u 0 Ω_u := by
    refine Env.FrozenKillStepsHeld2.of_v1_zero hfks ?_ ?_
    · intro π_b ℓ α₀ α τ_p_0 τ_p w hrb _ hsub hex hrv
      exact absurd hsub
        (hp2'.not_subject hrb (hrv.pinnable_of_not_exempt hwf'.consHidesNothing hex))
    · rintro π_b ℓ α₀ a τ_p_0 τ_p w ⟨hrb, hnv, ho, hh, ha_nh, hfr⟩
      have hlen := hw.curFrame_bindings_length
      have hlt := Env.lt_curFrame_length_of_findVarPos hpos
      have ho₀ : Ω.OutsideCurFrame π_b := by
        unfold Env.OutsideCurFrame at ho ⊢
        change (Ω.update π.pos root').curFrame.bindings.length ≤ π_b.pos at ho
        omega
      have hne : π_b.pos ≠ π.pos := by
        unfold Env.OutsideCurFrame at ho₀
        omega
      have hbπ : (Ω.update π.pos root').bindings[π_b.pos]? = Ω.bindings[π_b.pos]? := by
        rw [hbind, List.getElem?_set_ne (Ne.symm hne)]
      have hr₀ : EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
        (envRead_withUp_iff.mp hrb).of_bindings_getElem?_eq hbπ
      have hnv₀ : ¬ Ω.VisiblePath π_b := fun hv =>
        hnv ((Env.visiblePath_of_bindings_getElem?_eq hbπ).mpr hv)
      have hfr₀ : a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen := by
        simpa only [hΓu_frz] using hfr
      by_cases hγ : α₀ ∈ γs
      · have hnch : ¬ Ω.InsideFoldedHidingChain π_b α₀ := by
          intro hi
          rcases Env.InsideFoldedHidingChain.iff_exists.mp hi with hi | ⟨η, hc, -⟩
          · obtain ⟨π_f, e, S, Tau, n', αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, hpos', -, hrf, hmem⟩ := hi
            obtain ⟨rf, hlf, hrdf⟩ : ∃ rf, Ω.lookup π_f.pos = some rf ∧
                Read rf π_f.projs (.adt Tau n' false αs₂ τs₂ υs₂ ηs₂ ζ₂ φ₂) := by
              cases hrf with
              | base hl' hrd' => exact ⟨_, hl', hrd'⟩
            obtain ⟨⟨bf, rf'⟩, hgetf, hef⟩ := Option.map_eq_some_iff.mp hlf
            change rf' = rf at hef
            subst hef
            exact hne (hpos'.symm.trans (Env.hidden_pos_unique hnd hgetf hget
              (hrdf.hidden_subset α₀ (by simp [Value.hidden, hmem]))
              (hrd.hidden_subset α₀ (by simp [Value.hidden, hγ]))))
          · rw [Env.chain_eq_empty_of_fold_none hnd hfU hγ] at hc
            simp at hc
        obtain ⟨-, hs⟩ := hinv.fks1
          π_b ℓ α₀ (some a) τ_p_0 τ_p w (fun hx => hne hx.1) ⟨hr₀, hnv₀,
            .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (hγh α₀ hγ),
              Env.notMem_prot_of_fold_none hnd hfU hγ⟩), hnch⟩
        obtain ⟨Α, hN⟩ := hwf.toWellFormed.wellFormed_read_hctx hr₀
        have hval₀ := hwf.allLive_read_hctx hr₀
        obtain ⟨hlb, -⟩ := hN
        rcases BC.LftLe.eq_or_dead_of_le_noIn (γ := α₀)
            (fun c hc _ => hhw.hctx_unanch_of_dead hfU (.emptyDead rfl) hγ c hc) hlb rfl with h | h
        · cases h
          exact HasType.mono (hW.kill _) (hs (by simp))
        · exact absurd (BC.LftValid_some.mp hval₀.2.1) (by
            cases h with
            | dead hdeq hn => cases hdeq; exact fun hl => hn hl
            | emptyDead hdeq => cases hdeq)
      · have hh₀ : α₀ ∉ Ω.hidden.toFinset := fun hm =>
          ((hmemH α₀).mp (List.mem_toFinset.mp hm)).elim (fun h => hh (List.mem_toFinset.mpr h)) hγ
        by_cases haγ : a ∈ γs
        · have haH : a ∈ Ω.hidden := hγh a haγ
          have hne_a : a ≠ α₀ := fun he => hh₀ (List.mem_toFinset.mpr (he ▸ haH))
          have hnp : a ∉ Env.prot Γ Ω := Env.notMem_prot_of_fold_none hnd hfU haγ
          have hnch : ¬ Ω.InsideFoldedHidingChain π_b a := by
            intro hi
            rcases Env.InsideFoldedHidingChain.iff_exists.mp hi with hi | ⟨η, hc, -⟩
            · obtain ⟨π_f, e, S, Tau, n', αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, hpos', -, hrf, hmem⟩ := hi
              obtain ⟨bf, rf, hbf, hrdf⟩ := EnvRead.iff_bindings.mp hrf
              exact hne (hpos'.symm.trans (Env.hidden_pos_unique hnd hbf hget
                (hrdf.hidden_subset a (by simp [Value.hidden, hmem]))
                (hrd.hidden_subset a (by simp [Value.hidden, haγ]))))
            · rw [Env.chain_eq_empty_of_fold_none hnd hfU haγ] at hc
              simp at hc
          exact HasType.mono (hW.kill _)
            (hinv.fksVH π_b ℓ α₀ a τ_p_0 τ_p w hr₀ hnv₀ hne_a
              (.inr ⟨List.mem_toFinset.mpr haH, hnp, hnch⟩))
        · have ha₀ : a ∉ Ω.hidden.toFinset := fun hm =>
            ((hmemH a).mp (List.mem_toFinset.mp hm)).elim
              (fun h => ha_nh (List.mem_toFinset.mpr h)) haγ
          have hO₀ : Env.FksOuter D Δ Γ Ω := hinv.fksOuter
          exact HasType.mono (hW.kill _) (hO₀ π_b ℓ α₀ a τ_p_0 τ_p w ⟨hr₀, hnv₀, ho₀, hh₀, ha₀, hfr₀⟩)
  have hk' : Env.SimKitB D Δ Γ_u Ω_u := by
    have hpmb_raw : Env.PmbAnchorsHidden Γ_u (Ω.update π.pos root') :=
      Env.PmbAnchorsHidden.envWrite hk.pmbAnchorsHidden hw hr (fun x hx => by
          rw [Env.hctx_live] at hx ⊢
          rcases (hlive' x).mp ((Finset.mem_union.mp hx).imp id List.mem_toFinset.mp) with h | h
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h))
        (Env.PmbAnchorsHidden.envRead hk.pmbAnchorsHidden hr).adt_fields
        (fun _ => by simp only [Value.AnchorsDead]; exact id)
    have hphi_raw : Env.PhiFoldExists (Ω.update π.pos root') :=
      Env.PhiFoldExists.envWrite hk.phiFoldExists hw
        (Value.PhiOk.phiFoldExists ⟨fun h => absurd h (by simp),
          ((Env.PhiFoldExists.envRead hk.phiFoldExists hr).phiOk).2⟩)
    refine ⟨fun π_b ℓ α₀ β τ_p_0 τ_p τ_c v_c hr' hnd' => ?_, fun hr' => hphi_raw (envRead_withUp_iff.mp hr')⟩
    rw [← hctx_raw] at hnd' ⊢
    exact hpmb_raw π_b ℓ α₀ β τ_p_0 τ_p τ_c v_c (envRead_withUp_iff.mp hr') hnd'
  have hup' : Env.UpWf Γ_u Ω_u :=
    Env.UpWf.unfold hup₀ hγnl
      (fun c hc hcs => ((hmemH _).mp (List.mem_toFinset.mp (hup₀.1 c hc).1)).resolve_right
        fun hm => hcs (List.mem_toFinset.mpr hm))
      (fun q hq => (hA' q).mp hq)
      (fun c hc β hle x v hm' hβ => by
        rcases hmemb hm' with hm' | ⟨_, rfl⟩
        · exact hup₀.2.1 c (Finset.mem_sdiff.mp hc).1 β hle x v hm' hβ
        · rcases Finset.mem_union.mp (hwr.toBC_lifetimes_subset hβ) with hβ | hβ
          · exact hup₀.2.1 c (Finset.mem_sdiff.mp hc).1 β hle p.var root₀
              (List.mem_of_getElem? hget) hβ
          · simp only [Value.toBC, BC.Ty.lifetimes] at hβ
            obtain ⟨τ, hτ, hβτ⟩ := (mem_foldl_union_lifetimes.mp hβ).resolve_left (by simp)
            obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hτ
            exact hup_υ c hc β hle υ hυ hβτ)
      (hupHid.hreach_γ hup₀ hγh fun q hq => (hA' q).mp hq)
  have hcons' : ∀ Ω₀ : Env, Env.consAnonList [] Ω₀ = Ω₀ := fun _ => by simp [Env.consAnonList]
  have hvf : Env.VarPayloadsFrozen Γ Ω := hinv.core.varFrozen
  have hpf : Env.SimInvariant.PreFlip D Δ Γ_u [] Ω_u := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      Env.HiddenPinned2W.ofReal hp2',
      Env.AnchorsAcyclicW.ofReal ((show Env.AnchorsAcyclic Ω from
        hinv.core.anchorsAcyclic.real).of_subset fun q hq => (hA' q).mp hq),
      Env.FrozenKillSteps2W.ofReal (by simpa [Env.consAnonList] using hfks2),
      by rw [hcons']; exact hup'⟩
    · rw [hcons']
      exact hwf'
    · rw [hcons']
      exact hdrop
    · rw [hcons']
      exact hout
    · rw [hcons']
      exact houtA
    · rw [hcons']
      exact hcc'
    · rw [hcons']
      exact hbd
    · rw [hcons']
      exact hhw'
    · rw [hcons']
      exact hpin'
    · rw [hcons']
      exact hlinks'
    · rw [hcons']
      exact Env.frozenKillStepsHeld_zero.mpr hfks
    · rw [hcons']
      have hfγ : (γs, (none : Option Lifetime)) ∈ Ω.folds :=
        Env.mem_folds_of_mem_bindings (p := (_, root₀)) (List.mem_of_getElem? hget)
          (hrd.folds_subset _ (by simp [Value.folds]))
      exact Env.OuterRevealedCovered.of_outFrames_reveal_hctx hinv.core.outerRevealedCovered
        hwf hhw hinv.upWf hcc (fun q hq => by
          change q ∈ (Ω.update π.pos root').outFrames.bindings at hq
          rwa [Env.outFrames_bindings_update_of_lt Ω π.pos root'
            (Env.lt_curFrame_length_of_findVarPos hpos)] at hq)
        hfrγ (fun a ha hna => hhw.hctx_unanch_of_dead hfγ (.emptyDead rfl)
          (((hmemH a).mp ha).resolve_left hna)) hW
    · rw [hcons']
      have hac : Env.AnchorsContained Γ Ω := hinv.core.anchorsContained
      intro b w hm'
      exact (hw.anchorsContained hr (hr.anchorsContained hac) (fun _ h => h) hac b w hm').ctxLe hW
  have hll' : Env.LoansLandedOuter D Γ_u Ω_u :=
    hinv.landed.1.of_unfold_m98I hget (Env.lt_curFrame_length_of_findVarPos hpos) hnd hfU hA'
      hmemH hΓu_frz
  have hpl' : Env.PromiseLandedOuter D Γ_u Ω_u :=
    hinv.landed.2.of_unfold_m98I hget (Env.lt_curFrame_length_of_findVarPos hpos) hnd hfU hA'
      hmemH hΓu_live hΓu_frz
  have hou_u : Env.MembersUnexposed_m210C D Γ_u Ω_u := by
    have hmem_eq : Env.memLfts_m210C Γ_u Ω_u = Env.memLfts_m210C (Γ.extend γs []) (Ω.update π.pos root') := by
      have hlive_eq : Γ_u.live = (Γ.extend γs []).live := by
        ext a; rw [hΓu_live, BC.LftCtx.extend_nil_live]
      have hfrz_eq : Γ_u.frozen = (Γ.extend γs []).frozen := by
        rw [hΓu_frz, BC.LftCtx.extend_nil_frozen]
      simp only [Env.memLfts_m210C, Env.prot, Env.frz, hlive_eq, hfrz_eq]
      rfl
    unfold Env.MembersUnexposed_m210C at hou ⊢
    rw [hmem_eq]
    exact trackedUnexposed_withUp hou
  have hdo_raw : Env.OuterProtForms D Δ Γ_u (Ω.update π.pos root') :=
    unfold_outerProtForms hdo hinv.fks1 hr hw (Env.visiblePath_of_mutable hpos hm hu hn) hcurπ
      hmemH hΓu_frz hW_raw hnd
  have hdo_u : Env.OuterProtForms D Δ Γ_u Ω_u := fun π_b ℓ α₀ τ_p_0 τ_p w hr' hf' ho' hnv' hh' hp' hfz' => by
    rw [← hctx_raw]
    exact hdo_raw π_b ℓ α₀ τ_p_0 τ_p w (envRead_withUp_iff.mp hr')
      (fun hi => hf' (insideFoldedHidingChain_withUp_iff.mpr hi)) ho' hnv' hh' hp' hfz'
  have hdoK_raw : Env.OuterProtKillForms D Δ Γ_u (Ω.update π.pos root') :=
    unfold_outerProtKillForms hdoK hinv.fks1 hr hw
      (Env.visiblePath_of_mutable hpos hm hu hn) hcurπ hmemH hΓu_frz hW_raw hnd
  have hdoK_u : Env.OuterProtKillForms D Δ Γ_u Ω_u := fun π_b ℓ α₀ a τ_p_0 τ_p w hr' hf' ho' hnv' hh' hp' hfz' => by
    rw [← hctx_raw]
    exact hdoK_raw π_b ℓ α₀ a τ_p_0 τ_p w (envRead_withUp_iff.mp hr')
      (fun hi => hf' (insideFoldedHidingChain_withUp_iff.mpr hi)) ho' hnv' hh' hp' hfz'
  have hdoV_raw : Env.FksViewKillProt D Δ Γ_u (Ω.update π.pos root') :=
    unfold_fksViewKillProtW_m279I hdoV hinv.fksVH hnd hr hw hcurπ hmemH hγnh hΓu_frz hW_raw
  have hdoV_u : Env.FksViewKillProt D Δ Γ_u Ω_u := fun π_b ℓ α₀ a τ_p_0 τ_p w hr' hnv' ho' hh' ha' hf' => by
    rw [← hctx_raw]
    exact hdoV_raw π_b ℓ α₀ a τ_p_0 τ_p w (envRead_withUp_iff.mp hr') hnv' ho' hh' ha' hf'
  have hdoH_raw : Env.OuterProtKillFormsH_m281I D Δ Γ_u (Ω.update π.pos root') :=
    unfold_outerProtKillFormsH_m287A hdoH hinv.fksVH hwf hhw hinv.core.anchorsContained
      hinv.core.varFrozen hk.pmbAnchorsHidden hr hw hcurπ hmemH hΓu_live hΓu_frz hW_raw
  have hdoH_u : Env.OuterProtKillFormsH_m281I D Δ Γ_u Ω_u := fun π_b ℓ α₀ a τ_p_0 τ_p w hr' ho' hnv' ha' hp' hfz' hne' => by
    rw [← hctx_raw]
    exact hdoH_raw π_b ℓ α₀ a τ_p_0 τ_p w (envRead_withUp_iff.mp hr') ho' hnv' ha' hp' hfz' hne'
  have hfva_raw : Env.FksViewHidUnprot_m112D D Δ Γ_u (Ω.update π.pos root') :=
    unfold_fksViewHidUnprot_m272B hinv.fksVH hr hw
      (Env.visiblePath_of_mutable hpos hm hu hn) hmemH hγnh hΓu_live hW_raw hnd
  have hfva_u : Env.FksViewHidUnprot_m112D D Δ Γ_u Ω_u := fun π_b ℓ α₀ a τ_p_0 τ_p w hr' hnv' hne' hdisj' => by
    rw [← hctx_raw]
    refine hfva_raw π_b ℓ α₀ a τ_p_0 τ_p w (envRead_withUp_iff.mp hr') hnv' hne' ?_
    rcases hdisj' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨h1, h2, fun hi => h3 (insideFoldedHidingChain_withUp_iff.mpr hi)⟩
    · exact .inr ⟨h1, h2, fun hi => h3 (insideFoldedHidingChain_withUp_iff.mpr hi)⟩
  have hrb_raw : Env.RbHiddenEq (Ω.update π.pos root') :=
    hrb₀.ofNodeNo (.base hl hwr rfl) hr hc (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
      fun a ha => (hmemH a).mpr (.inl ha)
  have hrb_u : Env.RbHiddenEq Ω_u := fun π_b res ℓ α₀ α τ_p τs' β₀ β τ_f_0 τ_f hr' hβ =>
    hrb_raw π_b res ℓ α₀ α τ_p τs' β₀ β τ_f_0 τ_f (envRead_withUp_iff.mp hr') hβ
  exact Env.SimInvariant.PreFlip.toSimBO_m90I (hhh := Env.HeldHiddenWf.nil _)
    (hlo := by rw [hcons']; exact hll')
    (hplo := by rw [hcons']; exact hpl')
    (hou := by rw [hcons']; exact hou_u)
    (hnf := by
      rw [hcons']
      have hlt := Env.lt_curFrame_length_of_findVarPos hpos
      exact hnf₀.of_outerHid_m354A (Env.curFrame_bindings_length_update Ω π.pos root')
        (fun j hj => by change (Ω.update π.pos root').bindings[j]? = _; rw [hbind, List.getElem?_set_ne (by omega)])
        (by rw [hΓu_frz])
        (Env.frz_mono_of_anchors (by rw [hΓu_frz]) fun p hp => (hA' p).mpr hp)
        fun _ _ h hη => Env.chain_of_hidden (fun p hp => (hA' p).mpr hp)
          (fun y z hyz hz => ((hmemH z).mp hz).resolve_right fun hγ =>
            Env.not_anchor_target_of_fold_none hnd hfU hγ y hyz) h hη)
    (hrb := by rw [hcons']; exact hrb_u)
    (hmb := by
      rw [hcons']
      have hlt := Env.lt_curFrame_length_of_findVarPos hpos
      exact hmb₀.of_outerHid_m367B (Env.curFrame_bindings_length_update Ω π.pos root')
        (fun j hj => by change (Ω.update π.pos root').bindings[j]? = _; rw [hbind, List.getElem?_set_ne (by omega)])
        (by rw [hΓu_frz])
        (Env.frz_mono_of_anchors (by rw [hΓu_frz]) fun p hp => (hA' p).mpr hp)
        fun _ _ h hη => Env.chain_of_hidden (fun p hp => (hA' p).mpr hp)
          (fun y z hyz hz => ((hmemH z).mp hz).resolve_right fun hγ =>
            Env.not_anchor_target_of_fold_none hnd hfU hγ y hyz) h hη)
    (hfva := by rw [hcons']; exact hfva_u)
    (hvf := by
      rw [hcons']
      refine (hvf.write hw hmr.var_not_mem fun w hw' => hvf.read hr w ?_).mono hfrγ
      simpa [Call.varPayloads] using hw')
    (hk := hk')
    (hkh := ⟨hk'.pmbAnchorsHidden, hk'.phiFoldExists, hdo_u⟩) hpf
    (hks := ⟨by rw [hcons']; exact hdoK_u, by rw [hcons']; exact hdoV_u, by rw [hcons']; exact hdoH_u⟩)
    (hpin2V := by
      rw [hcons']
      have hvisπ : Ω.VisiblePath π := Env.visiblePath_of_mutable hpos hm hu hn
      have hnoext : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
        intro e S he
        have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
        simp at h'
      intro π_b ℓ α₀ a τ_p_0 τ_p w hr'_u hcur' hpin_a' haH'
      have hr' : EnvRead (Ω.update π.pos root') π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
        envRead_withUp_iff.mp hr'_u
      by_contra hnp
      have haΩ : a ∈ Ω.hidden := (hmemH a).mpr (.inl haH')
      have hno_γ_ch : ∀ γ ∈ γs, γ ∉ Ω.chain a := by
        intro γ hγ hγc
        refine hnp (Env.mem_prot_of_chain_live hγc
          ((hΓu_live γ).mpr (.inr hγ))
          (fun p hp => (hA' p).mpr hp) (fun z hz => ?_) haH')
        obtain ⟨c, hzc, -⟩ := Relation.TransGen.head'_iff.mp hz
        rcases (hmemH z).mp hzc.2 with h | h
        · exact .inl h
        · exact .inr ((hΓu_live z).mpr (.inr h))
      have hch_sub : ∀ η, η ∈ Ω.chain a → η ∈ (Ω.update π.pos root').chain a := by
        intro η hηc
        have key : ∀ {u}, Relation.TransGen (Env.ChainStep Ω) u a →
            Relation.TransGen (Env.ChainStep (Ω.update π.pos root')) u a := by
          intro u h
          induction h using Relation.TransGen.head_induction_on with
          | single hst =>
              have hu' : _ ∈ (Ω.update π.pos root').hidden :=
                ((hmemH _).mp hst.2).resolve_right fun hγ =>
                  hno_γ_ch _ hγ (Env.mem_chain.mpr (.single hst))
              exact .single ⟨(hA' _).mpr hst.1, hu'⟩
          | head hst ht ih =>
              have hu' : _ ∈ (Ω.update π.pos root').hidden :=
                ((hmemH _).mp hst.2).resolve_right fun hγ =>
                  hno_γ_ch _ hγ (Env.mem_chain.mpr (.head hst ht))
              exact .head ⟨(hA' _).mpr hst.1, hu'⟩ ih
        exact Env.mem_chain.mpr (key (Env.mem_chain.mp hηc))
      have hcur₀ : ¬ Ω.OutsideCurFrame π_b := by
        unfold Env.OutsideCurFrame at hcur' ⊢
        change ¬ (Ω.update π.pos root').curFrame.bindings.length ≤ π_b.pos at hcur'
        rwa [← hw.curFrame_bindings_length]
      have hP : Env.prot Γ Ω ⊆ Env.prot Γ_u Ω_u :=
        Env.prot_mono_of_anchors (fun x hx => (hΓu_live x).mpr (.inl hx))
          fun p hp => (hA' p).mpr hp
      rcases EnvWrite.read_cases hw hr' with ⟨hd, hr₀⟩ | ⟨S, hS, hRS⟩ | ⟨S, hπ, -⟩
      · obtain ⟨x, root_b', hb', hal'⟩ := hpin_a'
        change (Ω.update π.pos root').bindings[π_b.pos]? = some (.named x, root_b') at hb'
        obtain ⟨root_b₀, hb₀⟩ := hw.named_getElem? hb'
        have hpin₀ : Ω.PinnablePath a π_b := by
          refine ⟨x, root_b₀, hb₀, ?_⟩
          have hal₀ := EnvWrite.pinnableAlong_off (a := π.pos) (Q := π.projs) (k := π_b.pos)
            (root₀ := root_b₀) (P := π_b.projs) hw
            (by simp [Env.lookup, hb']) (by simp [Env.lookup, hb₀])
            (fun S hk hP => hd.1 ⟨hk.symm, by rw [hP]; exact List.prefix_append _ _⟩)
            (by cases hr' with
                | base hl' hrd' =>
                    simp only [Env.lookup, hb', Option.map_some, Option.some.injEq] at hl'
                    subst hl'
                    exact hrd') hal'
          intro P₁ e P₂ u hP hu hblk
          exact hal₀ P₁ e P₂ u hP hu (hblk.of_imp fun η hη => hη.imp_right (hch_sub η))
        exact hnp (hP (hinv.curHiddenPinned2V π_b ℓ α₀ a τ_p_0 τ_p w hr₀ hcur₀ hpin₀ haΩ))
      · cases S with
        | nil => cases Read.det hRS (.base rfl rfl)
        | cons e S =>
            have hpos_b : π_b.pos = π.pos := by rw [hS]; rfl
            have hprojs_b : π_b.projs = π.projs ++ e :: S := by rw [hS]; rfl
            obtain ⟨υ, hce, hυS⟩ := Read.cons_iff.mp hRS
            have hr₀ : EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
              cases e with
              | field k =>
                  have hc₁ : (Value.adt T n false (some (αs, θ₀)) τs υs γs none φ).childAt
                      (.field k) = some υ := hce
                  refine .base (by rw [hpos_b]; exact hl) ?_
                  rw [hprojs_b]
                  exact hrd.append (Read.cons_iff.mpr ⟨υ, hc₁, hυS⟩)
              | _ => simp [Value.childAt] at hce
            obtain ⟨x, root_b', hb', hal'⟩ := hpin_a'
            change (Ω.update π.pos root').bindings[π_b.pos]? = some (.named x, root_b') at hb'
            obtain ⟨root_b₀, hb₀⟩ := hw.named_getElem? hb'
            have hpin₀ : Ω.PinnablePath a π_b := by
              refine ⟨x, root_b₀, hb₀, fun P₁ e₁ P₂ u hP hu hblk => ?_⟩
              have hblk' : u.PinBlocks (fun η => η = a ∨ η ∈ (Ω.update π.pos root').chain a) :=
                hblk.of_imp fun η hη => hη.imp_right (hch_sub η)
              have hl₀ : Ω.lookup π_b.pos = some root_b₀ := by simp [Env.lookup, hb₀]
              have hrπ' : Read root_b' π.projs (.adt T n true none τs υs [] none false) := by
                cases hw.read_written with
                | base hl' hrd' =>
                    have hb'' : (Ω.update π.pos root').bindings[π.pos]? =
                        some (.named x, root_b') := hpos_b ▸ hb'
                    have hlk : (Ω.update π.pos root').lookup π.pos = some root_b' := by
                      simp [Env.lookup, hb'']
                    rw [hlk] at hl'
                    cases hl'
                    exact hrd'
              have hP' : π.projs ++ e :: S = P₁ ++ e₁ :: P₂ := hprojs_b.symm.trans hP
              rcases List.append_eq_append_iff.mp hP' with ⟨t, ht1, ht2⟩ | ⟨t, ht1, ht2⟩
              · cases t with
                | nil =>
                    simp only [List.append_nil, List.nil_append, List.cons.injEq] at ht1 ht2
                    subst ht1
                    rw [hpos_b, hl] at hl₀
                    cases hl₀
                    cases Read.det hu hrd
                    obtain ⟨γ, hγ, hγ_case⟩ := hblk
                    simp only [Value.ownHidden, Value.foldInfo] at hγ
                    rcases hγ_case with rfl | hγc
                    · exact hγnh _ hγ haH'
                    · exact hno_γ_ch γ hγ hγc
                | cons e₀ t' =>
                    simp only [List.cons_append, List.cons.injEq] at ht2
                    obtain ⟨rfl, rfl⟩ := ht2
                    have hu_sub : Read (.adt T n false (some (αs, θ₀)) τs υs γs none φ) (e :: t') u := by
                      rw [hpos_b, hl] at hl₀
                      cases hl₀
                      rw [ht1] at hu
                      obtain ⟨m, hm, hmu⟩ := hu.split
                      cases Read.det hm hrd
                      exact hmu
                    have hu' : Read root_b' P₁ u := by
                      rw [ht1]
                      refine hrπ'.append ?_
                      obtain ⟨c', hc', hcu⟩ := Read.cons_iff.mp hu_sub
                      cases e with
                      | field k => exact Read.cons_iff.mpr ⟨c', hc', hcu⟩
                      | _ => simp [Value.childAt] at hc'
                    exact hal' P₁ e₁ P₂ u hP hu' hblk'
              · cases t with
                | nil =>
                    simp only [List.append_nil, List.nil_append, List.cons.injEq] at ht1 ht2
                    subst ht1
                    rw [hpos_b, hl] at hl₀
                    cases hl₀
                    cases Read.det hu hrd
                    obtain ⟨γ, hγ, hγ_case⟩ := hblk
                    simp only [Value.ownHidden, Value.foldInfo] at hγ
                    rcases hγ_case with rfl | hγc
                    · exact hγnh _ hγ haH'
                    · exact hno_γ_ch γ hγ hγc
                | cons e₀ t' =>
                    obtain ⟨xv, vv, hbv, hvv⟩ := hvisπ
                    rw [← hpos_b, hb₀] at hbv
                    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hbv)
                    rw [ht1] at hvv
                    obtain ⟨-, hvo⟩ := (Read.visibleAlong_append hu (e₀ :: t')).mp hvv
                    obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvo
                    obtain ⟨T₁, n₁, hdr₁, τs₁, vs₁, ηs₁, ζ₁, φ₁, rfl, η, hη, -⟩ :=
                      Value.pinBlocks_visibleChildAt hblk hc'
                    have hnil := ((hwf.bindingsWf _ (List.mem_of_getElem? hb₀)).consHidesNothing
                      hD) P₁ T₁ n₁ hdr₁ τs₁ vs₁ ηs₁ ζ₁ φ₁ hu
                    subst hnil
                    simp at hη
            exact hnp (hP (hinv.curHiddenPinned2V π_b ℓ α₀ a τ_p_0 τ_p w hr₀ hcur₀ hpin₀ haΩ))
      · have hvis' : (Ω.update π.pos root').VisiblePath π := (hw.visiblePath_iff π hnoext).mpr hvisπ
        have hvis'' : (Ω.update π.pos root').VisiblePath (π_b ++ S) := hπ ▸ hvis'
        obtain ⟨x, r', hb', hv'⟩ := ((hr'.visiblePath_append S).mp hvis'').1
        obtain ⟨b', r'', hb'', hrd'⟩ := EnvRead.iff_bindings.mp hr'
        rw [hb'] at hb''
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb'')
        exact hhw'.not_mem_named (List.mem_of_getElem? hb') a
          (Read.toBC_lifetimes_subset hrd' hv' (by simp [Value.toBC, BC.Ty.lifetimes])) haH')

/-! ### Match places reached without shared loans -/

/-- `unfold_plain_sim_fit` from the full `sim_inv`. -/
theorem unfold_plain_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {π : Path} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty}
    {τs : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : Place Γ Ω p .mut (.adt T n false (some (αs, θ₀)) τs υs γs none φ) π)
    (hm : Ω.MutablePath π (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hu : Ω.UnfoldedPath π) (hn : PathElem.bot ∉ π.projs)
    (hw : EnvWrite Ω π (.adt T n true none τs υs [] none false) Ω')
    (hυlft : ∀ υ ∈ υs, ∀ a ∈ υ.toBC.lifetimes, a ∈ Ω.hidden → a ∈ γs)
    (hυinit : ∀ υ ∈ υs, ∀ a ∈ υ.initLfts, a ∈ Ω.hidden →
      a ∈ γs ∨ a ∈ Env.prot (Γ.extend γs []) Ω)
    (hupHid : Env.UpHidShortcut Γ Ω)
    (hup_υ : ∀ c ∈ Ω.upConstraints \ (Ω.upConstraints.filter fun c => c.shorter ∈ γs.toFinset),
      ∀ β, BC.LftLe Γ (some c.longer) (some β) → ∀ υ ∈ υs, β ∉ υ.toBC.lifetimes) :
    Env.SimInvariant D Δ
      (extendUp Γ γs (Ω.upConstraints.filter fun c => c.shorter ∈ γs.toFinset)) []
      (Ω'.withUp (Ω.upConstraints \ Ω.upConstraints.filter fun c => c.shorter ∈ γs.toFinset)) :=
  unfold_plain_sim_fit (hinv.toFit π γs) hp hm hu hn hw hυlft hυinit hinv.kitB
    (by simpa only [Env.consAnonList_nil] using hinv.outerProtForms)
    (by simpa only [Env.consAnonList_nil] using hinv.outerProtKillForms)
    (by simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt)
    (by simpa only [Env.consAnonList_nil] using hinv.outerProtKillFormsH)
    (hinv.unfoldMembers_m252B hp rfl (fun _ => Iff.rfl) (by
      cases hp with
      | base hf hl hi => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) hi rfl)
      (Env.lt_curFrame_length_of_findVarPos (hp.findVarPos_of_closed hinv.closedCycles)) hw)
    hinv.outerNFSyn_nil_m354A hinv.outerMbSyn_nil_m367B hinv.rbNil_m418B hupHid hup_υ

/-- A BC place reached with `immut` along a path that dereferences no shared borrow and enters no
    shared loan is reached with `mut` too. -/
theorem bcAccess_mut_of_noShared {Γ : BC.LftCtx} {τ τ' : BC.Ty} {ps : List BC.Proj}
    {Pi : BC.PathElems} (ha : BC.Ty.PlaceProj Γ τ ps .immut τ' Pi) :
    BC.NoShared τ Pi → BC.Ty.PlaceProj Γ τ ps .mut τ' Pi := by
  generalize hk : BC.Capa.immut = k at ha
  induction ha with
  | base hps hτ hps' => intro _; exact .baseOld hps hτ hps'
  | derefBox hv hps hps' _ ih =>
      intro hns
      subst hv hps'
      cases hns with
      | empty h => cases h
      | box hv' hp hns' =>
          cases hv'
          cases hp
          exact .derefBox rfl hps rfl (ih hk hns')
      | mutBorrow hv' => cases hv'
      | mutLoan hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldTuple hv' => cases hv'
      | fieldCons hv' => cases hv'
  | derefMutBorrow hv hps hps' _ _ ih =>
      intro hns
      subst hv hps'
      cases hns with
      | empty h => cases h
      | mutBorrow hv' hp hns' =>
          injection hv' with _ _ hτc
          subst hτc
          cases hp
          exact .derefMutBorrowOld rfl hps rfl (.inl rfl) (ih hk hns')
      | box hv' => cases hv'
      | mutLoan hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldTuple hv' => cases hv'
      | fieldCons hv' => cases hv'
  | derefShrBorrow hv hps hps' _ _ _ =>
      intro hns
      subst hv hps'
      cases hns with
      | empty h => cases h
      | box hv' => cases hv'
      | mutBorrow hv' => cases hv'
      | mutLoan hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldTuple hv' => cases hv'
      | fieldCons hv' => cases hv'
  | enterMutLoan hv hdead hps hps' _ ih =>
      intro hns
      subst hv hps'
      cases hns with
      | empty h => cases h
      | mutLoan hv' hp hns' =>
          injection hv' with _ hτ
          subst hτ
          cases hp
          exact .enterMutLoanOld rfl hdead hps rfl (ih hk hns')
      | box hv' => cases hv'
      | mutBorrow hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldTuple hv' => cases hv'
      | fieldCons hv' => cases hv'
  | enterShrLoan hv _ _ hps' _ _ =>
      intro hns
      subst hv hps'
      cases hns with
      | empty h => cases h
      | box hv' => cases hv'
      | mutBorrow hv' => cases hv'
      | mutLoan hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldTuple hv' => cases hv'
      | fieldCons hv' => cases hv'
  | enterResLoan hv hlive _ hps hps' _ ih =>
      intro hns
      subst hv hps'
      cases hns with
      | empty h => cases h
      | resLoan hv' hp hns' =>
          injection hv' with _ _ hτc _ _
          subst hτc
          cases hp
          exact .enterResLoanOld rfl hlive (.inl rfl) hps rfl (ih hk hns')
      | box hv' => cases hv'
      | mutBorrow hv' => cases hv'
      | mutLoan hv' => cases hv'
      | fieldTuple hv' => cases hv'
      | fieldCons hv' => cases hv'
  | fieldTuple hv hget hps hps' _ ih =>
      intro hns
      subst hv hps'
      cases hns with
      | empty h => cases h
      | fieldTuple hv' hget' hp hns' =>
          cases hv'
          cases hp
          rw [hget] at hget'
          cases hget'
          exact .fieldTupleOld rfl hget hps rfl (ih hk hns')
      | box hv' => cases hv'
      | mutBorrow hv' => cases hv'
      | mutLoan hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldCons hv' => cases hv'
  | fieldCons hv hget hps hps' _ ih =>
      intro hns
      subst hv hps'
      cases hns with
      | empty h => cases h
      | fieldCons hv' hget' hp hns' =>
          cases hv'
          cases hp
          rw [hget] at hget'
          cases hget'
          exact .fieldConsOld rfl hget hps rfl (ih hk hns')
      | box hv' => cases hv'
      | mutBorrow hv' => cases hv'
      | mutLoan hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldTuple hv' => cases hv'

/-- `bcAccess_mut_of_noShared` at an environment place. -/
theorem bcEnvAccess_mut_of_noShared {Γ : BC.LftCtx} {Ω : BC.Env} {p : BC.Place}
    {τ : BC.Ty} {π : BC.Path} (ha : BC.Env.PlaceProj Γ Ω p .immut τ π)
    (hns : BC.EnvNoShared Ω π) : BC.Env.PlaceProj Γ Ω p .mut τ π := by
  cases ha with
  | base hf hl hacc hπ =>
      subst hπ
      cases hns with
      | base hl' hns' =>
          rw [hl] at hl'
          cases hl'
          exact .baseOld hf hl (bcAccess_mut_of_noShared hacc hns') rfl

/-- An LLBCα place evaluation with `mut` is one with `immut`. -/
theorem PlaceEval.immut_of_mut {Γ : BC.LftCtx} {Ω : Env} {π π' : Path} {v v' : Value}
    {P : Projs} (h : PlaceEval Γ Ω π v P .mut v' π') : PlaceEval Γ Ω π v P .immut v' π' := by
  generalize hk : Capa.mut = k at h
  induction h with
  | base hP hv => exact .base hP hv
  | ifThenElse hv _ ih => exact .ifThenElse hv (ih hk)
  | derefBox hv hP _ ih => exact .derefBox hv hP (ih hk)
  | derefMutBorrow hv hP _ _ ih => exact .derefMutBorrow hv hP (.inr (.inl rfl)) (ih hk)
  | derefMutBorrowDerefCapa _ _ hk' => subst hk; cases hk'
  | derefPinnedMutBorrow _ _ hc =>
      subst hk
      rcases hc with hc | ⟨_, hc, _⟩
      · cases hc
      · cases hc
  | derefShrBorrow _ _ hc =>
      subst hk
      rcases hc with hc | ⟨_, hc, _⟩
      · cases hc
      · cases hc
  | enterSharedLoan _ hne => subst hk; exact (hne rfl).elim
  | enterVirtualMutLoan _ hc =>
      subst hk
      rcases hc with hc | ⟨_, hc⟩
      · cases hc
      · cases hc
  | enterFakeMutLoan hv _ ih => exact .enterFakeMutLoan hv (ih hk)
  | cyclicMutLoan hv hb _ ih => exact .cyclicMutLoan hv hb (ih hk)
  | enterVirtualBottom hv _ ih => exact .enterVirtualBottom hv (ih hk)
  | enterDeadMutBorrow hv _ ih => exact .enterDeadMutBorrow hv (ih hk)
  | enterDeadShrBorrow hv _ ih => exact .enterDeadShrBorrow hv (ih hk)
  | enterActivatedResBorrow hv _ ih => exact .enterActivatedResBorrow hv (ih hk)
  | cyclicResBorrow hv hP _ hl _ ih => exact .cyclicResBorrow hv hP (.inr (.inl rfl)) hl (ih hk)
  | enterReservedLoan hv _ _ ih => exact .enterReservedLoan hv (.inr (.inl rfl)) (ih hk)
  | enterActivatedResLoan hv _ ih => exact .enterActivatedResLoan hv (ih hk)
  | fieldTuple hv hget hP _ ih => exact .fieldTuple hv hget hP (ih hk)
  | fieldAdt hv hget hP _ ih => exact .fieldAdt hv hget hP (ih hk)
  | fieldVariants hv hget hP _ ih => exact .fieldVariants hv hget hP (ih hk)

/-- An LLBCα place reached with `mut` is reached with `immut`. -/
theorem Place.immut_of_mut {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place} {v : Value} {π : Path}
    (h : Place Γ Ω p .mut v π) : Place Γ Ω p .immut v π := by
  cases h with
  | base hf hl he => exact .base hf hl he.immut_of_mut

/-- A mutable path enters no shared loan. -/
theorem Env.MutablePath.noShared {Ω : Env} {π : Path} {v : Value} {root : Value}
    (hm : Ω.MutablePath π v) (hl : Ω.lookup π.pos = some root) : Ω.NoShared π := by
  intro π' vis ℓ α w hr hpre
  obtain ⟨hpos, R, hR⟩ := hpre
  obtain ⟨root', hl', hrd⟩ : ∃ root', Ω.lookup π'.pos = some root' ∧
      Read root' π'.projs (.shrLoan vis ℓ α w) := by
    cases hr with
    | base hl' hrd => exact ⟨_, hl', hrd⟩
  have hpos' : π'.pos = π.pos := hpos
  rw [hpos', hl] at hl'
  cases hl'
  have hcut := hm root hl
  have hR' : π.projs = π'.projs ++ PathElem.loan :: R := by
    rw [← hR]
    show (π'.projs ++ [PathElem.loan]) ++ R = _
    simp
  have hh := MutRead.ancestor_head hcut hrd ⟨PathElem.loan :: R, hR'.symm⟩ (by
    intro he
    rw [he] at hR'
    simp at hR')
  simp [Value.mutableSpineHead] at hh

end BorrowCheck.LLBCA
