module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.Sim.Call.FnPtrCollapseHctx
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterProt
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Pin
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport
public import BorrowCheck.BC.Proofs.HR.FnptrViews

/-!
# Discharge of G-19 at the fresh-lifetime End of Eval-CallPtr-Body-Return

`reports/bc3-inv-g19.md` §2.2, "Discharge": R1′ (`Env.VisibleHiddenProt`) at the End of `γ` after a
call through a function pointer, in `Γ = kill(Γ.freshBelow γ, {γ})`. A named binding of the caller's
frame after the call is either a binding the callee kept, or one in which the output was written
at a visible path (`OutcomeCallerFrame`). Off the output, a visible mutable borrow's initial
lifetime is an initial lifetime of the kept binding, which the G-19 carry (`CallerInitProt`, at
`Z = Γ.live`, `γ` excluded) roots at `Γ.live`. Inside the output, a borrow whose view is live in
`Γ` is rooted through its view (well-formedness, `Env.lftLe_hctx_rooted`). The only other views are
`γ` and `∅` (`callPtr_output_view_fresh`), and they do not occur: the instantiated output is a
subtype of the all-live `τ_out` in the `fnptr` mode of the pin, which keeps a view below every
visible mutable-borrow view (`BC.SubtypeM.fnptr_covView_live`, `callPtr_output_view_not_fresh`).
-/

@[expose] public section

open scoped Classical

namespace BorrowCheck.LLBCA.Call

/-- **The caller's named bindings at the call, rooted at the caller's live lifetimes**: L7.1 at
    the caller's environment `Ω`, across the evaluation of the function-pointer operand (it only
    moves values out, and a function pointer holds no folded value). -/
theorem Env.NamedInitRooted.of_fnPtr_operand {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω Ω₁ : Env} {op : BC.Operand} {f : String} {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (hi : Env.SimInvariant D Δ Γ [] Ω)
    (heop : EvalOp D Δ Γ' Ω op (.fnPtr f τs τ_fn τ_fn_0) Ω₁) :
    Env.NamedInitRooted Γ.live Ω₁ := by
  refine (Env.NamedInitRooted.of_simInvariant hi).of_shrink (EvalOp.namedInitShrink heop) ?_
  refine Env.anchors_mem_of_folds fun fd hfd => ?_
  have hm := (EvalOp.folds_perm_fnPtr heop rfl).mem_iff.mpr hfd
  rw [Env.folds_consAnon] at hm
  simpa [Value.folds] using hm

/-- **A lifetime above one rooted at `Z` is rooted at `Z`** in `Γ^Ω`, when the stored constraints
    from `Z` stay in `Z`: a step along a stored constraint stays in `Z`, a step along an anchor
    pair reaches a hidden lifetime from `Z`, and no lifetime rooted at `Z` is dead in `Γ^Ω`. -/
theorem Env.lftLe_hctx_rooted {Γ : BC.LftCtx} {Ω : Env} {Z : Finset Lifetime}
    (hZ : Z ⊆ Γ.live) (hcl : ∀ c ∈ Γ.constraints, c.shorter ∈ Z → c.longer ∈ Z)
    (hX : ∀ a ∈ Ω.hidden, a ∉ Γ.live) (hup : ∀ c ∈ Ω.upConstraints, c.longer ∈ Z)
    {a b : Option Lifetime} (h : BC.LftLe (Env.hctx Γ Ω) a b) :
    ∀ x, a = some x → x ∈ Z ∪ Ω.reach Z → ∃ y, b = some y ∧ y ∈ Z ∪ Ω.reach Z := by
  induction h with
  | refl he =>
      intro x hx hm
      exact ⟨x, he ▸ hx, hm⟩
  | @assum α β hc =>
      intro x hx hm
      cases hx
      refine ⟨β, rfl, ?_⟩
      rcases Env.mem_hctx_constraints.mp hc with hc | ⟨hp, hη⟩ | ⟨hcu, -, -, -⟩
      · rcases Finset.mem_union.mp hm with hz | hr
        · exact Finset.mem_union_left _ (hcl _ hc hz)
        · exact absurd (Γ.liveValid _ hc).1
            (hX α (List.mem_toFinset.mp (Env.reach_subset_hidden Ω Z hr)))
      · refine Finset.mem_union_right _ (Env.mem_reach.mpr ?_)
        have hβh : β ∈ Ω.hidden := Env.mem_hidden_of_mem_anchors hp
        rcases Finset.mem_union.mp hm with hz | hr
        · exact ⟨α, hz, .single ⟨hp, hβh⟩⟩
        · obtain ⟨ζ₀, hζ₀, hr₀⟩ := Env.mem_reach.mp hr
          exact ⟨ζ₀, hζ₀, .tail hr₀ ⟨hp, hβh⟩⟩
      · exact Finset.mem_union_left _ (hup _ hcu)
  | trans _ _ ih₁ ih₂ =>
      intro x hx hm
      obtain ⟨y, hy, hym⟩ := ih₁ x hx hm
      exact ih₂ y hy hym
  | deadLe hd =>
      intro x hx hm
      subst hx
      cases hd with
      | emptyDead hα_eq => cases hα_eq
      | dead hα_eq hn =>
          cases hα_eq
          exfalso
          apply hn
          rcases Finset.mem_union.mp hm with hz | hr
          · exact Finset.mem_union_left _ (hZ hz)
          · exact Finset.mem_union_right _ (Env.reach_subset_hidden Ω Z hr)

/-- **G-19 (R1′ at the CallPtr End), from the carry**: every mutable borrow at a visible path of a
    named binding of the caller's frame after the call, with a hidden initial lifetime, has it
    reached from `Γ_kill.live`, given `Γ_base.live ⊆ Γ_call.live` and `Γ_base.live ⊆ Γ_kill.live`
    (with `Γ_kill.live ⊆ Γ_out.live` closed under `Γ_out.constraints`), and for the visible mutable
    borrows of the written outputs, a view live in `Γ_kill` or that very protection (`hout`). -/
theorem callPtr_visibleHiddenProt {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_base Γ_call Γ_out Γ_kill : BC.LftCtx}
    {Ω₁ Ωr : Env} {F : Finset Lifetime} {Pv : Value → Prop} (hD : D.WellFormed)
    (hir : Env.SimInvariant D Δ Γ_out [] Ωr)
    (hcaller : OutcomeCallerFrame F Pv (CallerFacts D Δ Γ_call Ω₁) Ω₁ (.state .unit Γ_out Ωr))
    (hbase_call : Γ_base.live ⊆ Γ_call.live)
    (hbase_kill : Γ_base.live ⊆ Γ_kill.live)
    (hkill_out : Γ_kill.live ⊆ Γ_out.live)
    (hcl : ∀ c ∈ Γ_out.constraints, c.shorter ∈ Γ_kill.live → c.longer ∈ Γ_kill.live)
    (hup : ∀ c ∈ Ωr.upConstraints, c.longer ∈ Γ_kill.live)
    (hroot : Env.NamedInitRooted Γ_base.live Ω₁)
    (hout : ∀ v, Pv v → ∀ (x : String) (root : Value) (P S : PathElems) (ℓ : LoanId)
      (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      (BC.Binder.named x, root) ∈ Ωr.curFrame.bindings → root.VisibleAlong (P ++ S) →
      Read root P v → v.VisibleAlong S → Read v S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      α₀ ∈ Ωr.hidden → (∃ x, α = some x ∧ x ∈ Γ_kill.live) ∨ α₀ ∈ Env.prot Γ_kill Ωr) :
    Env.VisibleHiddenProt Γ_kill Ωr := by
  intro x root Pc ℓ α₀ α τ_p_0 τ_p w hmem hva hr hh
  have hXnl' : ∀ a ∈ Ωr.hidden, a ∉ Γ_out.live := fun a ha =>
    hir.hiddenWf.not_live a (by simpa [Env.consAnonList] using ha)
  have hXnl : ∀ a ∈ Ωr.hidden, a ∉ Γ_kill.live := fun a ha hl => hXnl' a ha (hkill_out hl)
  have hXnl_b : ∀ a ∈ Ωr.hidden, a ∉ Γ_base.live := fun a ha hl => hXnl a ha (hbase_kill hl)
  have hα₀ : α₀ ∈ (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).initLfts := by simp [Value.initLfts]
  /- an initial lifetime of a binding carrying the facts is protected -/
  have hprot : ∀ u, CallerFacts D Δ Γ_call Ω₁ Γ_out Ωr u → α₀ ∈ u.initLfts →
      α₀ ∈ Env.prot Γ_kill Ωr := fun u hu hm =>
    Env.reach_mono hbase_kill ((hu.2.1 Γ_base.live hbase_call hroot).initProtAt hXnl_b α₀ hm hh)
  obtain ⟨_, _, _, _, hcase⟩ := hcaller hmem
  rcases hcase with ⟨-, hPb⟩ | ⟨u_c, P, v, -, hPb, hPv, hvisP, hwr⟩
  · exact hprot root hPb (Read.initLfts_subset hr hva hα₀)
  · by_cases hpre : P <+: Pc
    · obtain ⟨S, rfl⟩ := hpre
      have hrS : Read v S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
        obtain ⟨mid, hmid, hrest⟩ := hr.split
        rw [Read.det hmid hwr.readback] at hrest
        exact hrest
      rcases hout v hPv x root P S ℓ α₀ α τ_p_0 τ_p w hmem hva hwr.readback
          (Value.visibleAlong_append_read hva hwr.readback) hrS hh with ⟨y, rfl, hy⟩ | hp
      · have hmemR : (BC.Binder.named x, root) ∈ (Env.consAnonList [] Ωr).bindings := by
          simpa only [Env.consAnonList] using Env.mem_bindings_of_mem_curFrame hmem
        have hW := hir.core.wellFormedAndLive.bindingsWf _ hmemR
        simp only [Env.consAnonList] at hW
        obtain ⟨Αc, hwc⟩ := hW.read hr hD
        obtain ⟨z, hz, hzm⟩ := Env.lftLe_hctx_rooted hkill_out hcl
          (fun a ha => hXnl' a ha) hup hwc.1 y rfl (Finset.mem_union_left _ hy)
        cases hz
        rcases Finset.mem_union.mp hzm with hl | hp
        · exact absurd hl (hXnl _ hh)
        · exact hp
      · exact hp
    · have hvis_c : u_c.VisibleAlong Pc :=
        (hwr.visibleAlong_iff Pc fun e S h => hpre ⟨e :: S, h.symm⟩).mp hva
      apply hprot u_c hPb
      rcases hwr.read_cases hr with ⟨-, hs⟩ | ⟨S, hS, -⟩ | ⟨S, -, hne, old, hold, hwo⟩
      · exact Read.initLfts_subset hs hvis_c hα₀
      · exact absurd ⟨S, hS.symm⟩ hpre
      · obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hne
        have hown : α₀ ∈ (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).ownInitLfts := by
          simp [Value.ownInitLfts]
        rw [hwo.ownInitLfts_cons] at hown
        exact Read.initLfts_subset hold hvis_c (Value.ownInitLfts_subset_initLfts old hown)

/-- The stored constraints of `Γ` from `(Γ.kill A).live` stay in `(Γ.kill A).live`. -/
theorem LftCtx.kill_constraints_closed (Γ : BC.LftCtx) (A : Finset Lifetime) :
    ∀ c ∈ Γ.constraints, c.shorter ∈ (Γ.kill A).live → c.longer ∈ (Γ.kill A).live := by
  intro c hc hs
  refine Finset.mem_filter.mpr ⟨(Γ.liveValid c hc).2, ?_⟩
  rintro ⟨γ, hγ, hle⟩
  exact (Finset.mem_filter.mp hs).2 ⟨γ, hγ, .trans (.assum hc) hle⟩

/-- The stored constraints of `Γ.freshBelow γ` from the live lifetimes of `Γ` stay among them:
    `γ` is only ever the shorter end of the added constraints. -/
theorem LftCtx.freshBelow_constraints_closed {Γ : BC.LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) :
    ∀ c ∈ (Γ.freshBelow γ).constraints, c.shorter ∈ Γ.live → c.longer ∈ Γ.live := by
  intro c hc hs
  rcases Finset.mem_union.mp hc with hc | hc
  · exact (Γ.liveValid c hc).2
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hc
    exact absurd hs hγ

/-- **The views of the output's visible mutable borrows are live in `Γ.freshBelow γ`**: the BC view
    of the output is the instantiated output (`CallOutputValue`), whose lifetimes are the lifetime
    arguments (live in `Γ.freshBelow γ`) and those of the type arguments, `replace_dead` instances
    (`γ` or not dead). The view `γ` is excluded by `callPtr_output_view_not_fresh`. -/
theorem callPtr_output_view_fresh {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_bc Γ_l : BC.LftCtx}
    {γ : Lifetime}
    {ν : SymbolicId → SymbolicId} {f : String} {lγ : List Lifetime} {τs_i τs_v : List BC.Ty}
    {ρ : Lifetime → Lifetime} {v : Value} {f_d : BC.FunDecl} (hdecl : D.HasFunDecl f f_d)
    (hlγ : ∀ α ∈ lγ, BC.LftLive (Γ_bc.freshBelow γ) α) (hτsym : ∀ τ ∈ τs_i, τ.symbolicIds = ∅)
    (hinst : τs_i = τs_v.map
      (fun x => BC.Ty.replaceDead (Γ_bc.freshBelow γ) γ (BC.Ty.substLifetimes ρ x)))
    (hPv : CallOutputValue D Δ Γ_l ν f lγ τs_i v)
    {S : PathElems} {ℓ : LoanId} {α₀ x : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hvis : v.VisibleAlong S) (hr : Read v S (.mutBorrow ℓ α₀ (some x) τ_p_0 τ_p w)) :
    x ∈ (Γ_bc.freshBelow γ).live := by
  have hτsγ : τs_i.map (BC.Ty.substSymbolicIds ν) = τs_i :=
    (List.map_congr_left (fun τ hτ =>
      BC.Ty.substSymbolicIds_eq_self_of_symbolicIds τ (hτsym τ hτ))).trans (List.map_id _)
  have heq := hPv.2 f_d hdecl
  rw [hτsγ, Value.toBCWithSymbolicIds] at heq
  have hm : x ∈ v.toBC.lifetimes :=
    Read.toBC_lifetimes_subset hr hvis (by simp [Value.toBC, BC.Ty.lifetimes])
  rw [← value_lifetimes_substSymbols ν, heq] at hm
  rcases BC.Ty.mem_substDecl_lifetimes _ hm with h | ⟨τ, hτ, hmτ⟩
  · obtain ⟨α, hα, hαx⟩ := List.mem_map.mp h
    cases hαx
    exact hlγ x hα
  · rw [hinst] at hτ
    obtain ⟨τ₀, -, rfl⟩ := List.mem_map.mp hτ
    rcases BC.lifetimes_replaceDead hmτ with h | ⟨-, hnd⟩
    · subst h
      exact Finset.mem_insert_self _ _
    · exact by_contra fun hn => hnd (BC.LftDead.dead rfl hn)

/-- A step along a visible path keeps the covariant views of the BC view (`BC.Ty.CovView`):
    `toBC` converts the child at a visible position of a borrow's current value, a loan's
    content, a box, a tuple, an unfolded constructor or a conditional. -/
theorem Value.covView_visibleChildAt {D : BC.DeclCtx} (ν : SymbolicId → SymbolicId) {v c : Value}
    {e : PathElem} (h : v.visibleChildAt e = some c) {g : Option Lifetime}
    (hc : BC.Ty.CovView D (c.toBC.substSymbolicIds ν) g) :
    BC.Ty.CovView D (v.toBC.substSymbolicIds ν) g := by
  rw [BC.Ty.CovView.iff]
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.visibleChildAt] at h
          simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covViewChild, List.map_map]
          exact ⟨_, List.mem_map_of_mem (List.mem_of_getElem? h), hc⟩
      | _ => simp [Value.visibleChildAt] at h
  | mutBorrow =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covViewChild]
          exact .inr hc
      | _ => simp [Value.visibleChildAt] at h
  | fakeMutLoan =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covViewChild]
          exact hc
      | _ => simp [Value.visibleChildAt] at h
  | shrLoan vis =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          cases vis with
          | false =>
              rw [← BC.Ty.CovView.iff]
              simpa only [Value.toBC] using hc
          | true =>
              simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covViewChild]
              exact hc
      | _ => simp [Value.visibleChildAt] at h
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at h
              subst h
              simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covViewChild]
              exact hc
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | box =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covViewChild]
          exact hc
      | _ => simp [Value.visibleChildAt] at h
  | adt T n cons =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp only [Value.visibleChildAt] at h
              simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covViewChild, List.map_map]
              exact ⟨_, List.mem_map_of_mem (List.mem_of_getElem? h), hc⟩
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | variants T n τs vs V =>
      cases e with
      | field i =>
          simp only [Value.visibleChildAt] at h
          by_cases hn : n < V.length
          · rw [if_pos hn] at h
            simp only [Value.toBC, BC.Ty.substSymbolicIds_variants, BC.Ty.covViewChild]
            refine ⟨(vs.map Value.toBC).map (BC.Ty.substSymbolicIds ν), ?_,
              _, List.mem_map_of_mem (List.mem_map_of_mem (List.mem_of_getElem? h)), hc⟩
            exact List.mem_map.mpr ⟨some (vs.map Value.toBC),
              List.mem_of_getElem? (List.getElem?_set_self hn), rfl⟩
          · rw [if_neg hn] at h
            cases h
      | _ => simp [Value.visibleChildAt] at h
  | ifThenElse s b =>
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          cases b with
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.substSymbolicIds,
                BC.Ty.covViewChild]
              exact .inr hc
          | true =>
              simp only [Value.toBC, ↓reduceIte, BC.Ty.substSymbolicIds, BC.Ty.covViewChild]
              exact .inl hc
      | _ => simp [Value.visibleChildAt] at h
  | _ => simp [Value.visibleChildAt] at h

/-- **The view of a visible mutable borrow is a covariant view of the BC view.** -/
theorem Read.covView_toBC {D : BC.DeclCtx} (ν : SymbolicId → SymbolicId) {v : Value}
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hvis : v.VisibleAlong S) (hr : Read v S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    BC.Ty.CovView D (v.toBC.substSymbolicIds ν) α := by
  induction S generalizing v with
  | nil =>
      have he := Read.det hr (.base rfl rfl)
      subst he
      rw [BC.Ty.CovView.iff]
      simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covViewChild,
        BC.LftVar.monadLift_eq_ofOpt]
      exact .inl trivial
  | cons e S ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      obtain ⟨c', hc', hv'⟩ := Value.visibleAlong_cons.mp hvis
      obtain rfl : c' = c :=
        Option.some.inj ((Value.childAt_of_visibleChildAt hc').symm.trans hc)
      exact Value.covView_visibleChildAt ν hc' (ih hv' hcr)

/-- **No visible mutable borrow of the output has view `γ` or `∅`**: the instantiated output is
    a subtype of the all-live `τ_out` in the `fnptr` mode of the pin (`BC.FunDecl.callPtr_collapse`),
    which keeps a view below each of its covariant views (`BC.SubtypeM.fnptr_covView_live`). -/
theorem callPtr_output_view_not_fresh {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_bc Γ_l : BC.LftCtx}
    {γ : Lifetime} {ν : SymbolicId → SymbolicId} {f : String} {lγ : List Lifetime}
    {τs_i : List BC.Ty} {v : Value} {f_d : BC.FunDecl} {τ_out : BC.Ty}
    (hD : D.WellFormed) (hγ : γ ∉ Γ_bc.live) (hdecl : D.HasFunDecl f f_d)
    (hτsym : ∀ τ ∈ τs_i, τ.symbolicIds = ∅)
    (hsigF : BC.SubtypeM D Δ.toBC (Γ_bc.freshBelow γ) ∅ .fnptr
      (BC.Ty.substFunDecl f_d lγ τs_i f_d.output) τ_out)
    (hwout : τ_out.WellFormed D Δ.toBC) (hliveout : τ_out.LiveLifetimes Γ_bc)
    (hPv : CallOutputValue D Δ Γ_l ν f lγ τs_i v)
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hvis : v.VisibleAlong S) (hr : Read v S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hα : α = none ∨ α = some γ) : False := by
  have hτsγ : τs_i.map (BC.Ty.substSymbolicIds ν) = τs_i :=
    (List.map_congr_left (fun τ hτ =>
      BC.Ty.substSymbolicIds_eq_self_of_symbolicIds τ (hτsym τ hτ))).trans (List.map_id _)
  have heq := hPv.2 f_d hdecl
  rw [hτsγ, Value.toBCWithSymbolicIds] at heq
  have hcov := Read.covView_toBC (D := D) ν hvis hr
  rw [heq] at hcov
  exact BC.SubtypeM.fnptr_covView_live hD hγ hsigF hwout hliveout hcov hα

/-- **Discharge of G-19** (R1′ at the fresh-lifetime End of Eval-CallPtr-Body-Return), generalized
    to decoupled `(Γ_bc, Γ_l)` and post-call context `Γ_out` with `Γ_kill = Γ_out.kill {γ}`. -/
theorem callPtr_visibleHiddenProtAll_m395A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_bc Γ_l Γ_out : BC.LftCtx}
    {γ : Lifetime} {Ω Ω₁ Ωr : Env} {op : BC.Operand} {f : String} {τs_v : List BC.Ty}
    {τ_fn τ_fn_0 : BC.Ty} {ν : SymbolicId → SymbolicId} {lγ : List Lifetime}
    {τs_i : List BC.Ty} {ρ : Lifetime → Lifetime} {f_d : BC.FunDecl} (hD : D.WellFormed)
    (hi : Env.SimInvariant D Δ Γ_l [] Ω) (hγ_bc : γ ∉ Γ_bc.live)
    (hbc_kill : Γ_bc.live ⊆ (Γ_out.kill {γ}).live)
    (hl_kill : Γ_l.live ⊆ (Γ_out.kill {γ}).live)
    (heop : EvalOp D Δ (Γ_l.freshBelow γ) Ω op (.fnPtr f τs_v τ_fn τ_fn_0) Ω₁)
    (hcaller : OutcomeCallerFrame (Γ_l.freshBelow γ).live
      (CallOutputValue D Δ (Γ_l.freshBelow γ) ν f lγ τs_i)
      (CallerFacts D Δ (Γ_l.freshBelow γ) Ω₁) Ω₁ (.state .unit Γ_out Ωr))
    (hir : Env.SimInvariant D Δ Γ_out [] Ωr) (hdecl : D.HasFunDecl f f_d)
    (hlγ : ∀ α ∈ lγ, BC.LftLive (Γ_bc.freshBelow γ) α) (hτsym : ∀ τ ∈ τs_i, τ.symbolicIds = ∅)
    (hinst : τs_i = τs_v.map
      (fun x => BC.Ty.replaceDead (Γ_bc.freshBelow γ) γ (BC.Ty.substLifetimes ρ x)))
    {τ_out : BC.Ty}
    (hsigF : BC.SubtypeM D Δ.toBC (Γ_bc.freshBelow γ) ∅ .fnptr
      (BC.Ty.substFunDecl f_d lγ τs_i f_d.output) τ_out)
    (hwout : τ_out.WellFormed D Δ.toBC) (hliveout : τ_out.LiveLifetimes Γ_bc)
    (hup : ∀ c ∈ Ωr.upConstraints, c.longer ∈ (Γ_out.kill {γ}).live) :
    Env.VisibleHiddenProt (Γ_out.kill {γ}) Ωr :=
  callPtr_visibleHiddenProt (Γ_base := Γ_l) (Γ_call := Γ_l.freshBelow γ) (Γ_out := Γ_out)
    (Γ_kill := Γ_out.kill {γ}) hD hir hcaller (fun _ h => Finset.mem_insert_of_mem h)
    hl_kill (fun _ h => (Finset.mem_filter.mp h).1)
    (LftCtx.kill_constraints_closed Γ_out {γ}) hup
    (Env.NamedInitRooted.of_fnPtr_operand hi heop)
    fun v hPv _ _ _ S ℓ α₀ α τ_p_0 τ_p w _ _ _ hvis hr _ => by
      cases α with
      | none =>
          exact (callPtr_output_view_not_fresh hD hγ_bc hdecl hτsym hsigF hwout hliveout hPv
            hvis hr (.inl rfl)).elim
      | some x =>
          rcases Finset.mem_insert.mp
              (callPtr_output_view_fresh hdecl hlγ hτsym hinst hPv hvis hr) with rfl | hx
          · exact (callPtr_output_view_not_fresh hD hγ_bc hdecl hτsym hsigF hwout hliveout
              hPv hvis hr (.inr rfl)).elim
          · exact .inl ⟨x, rfl, hbc_kill hx⟩

/-- `callPtr_visibleHiddenProtAll_m395A` under the premise of the hard End. -/
theorem callPtr_visibleHiddenProtIfHard {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_bc Γ_l Γ_out : BC.LftCtx}
    {γ : Lifetime} {Ω Ω₁ Ωr : Env} {op : BC.Operand} {f : String} {τs_v : List BC.Ty}
    {τ_fn τ_fn_0 : BC.Ty} {ν : SymbolicId → SymbolicId} {lγ : List Lifetime}
    {τs_i : List BC.Ty} {ρ : Lifetime → Lifetime} {f_d : BC.FunDecl} (hD : D.WellFormed)
    (hi : Env.SimInvariant D Δ Γ_l [] Ω) (hγ_bc : γ ∉ Γ_bc.live)
    (hbc_kill : Γ_bc.live ⊆ (Γ_out.kill {γ}).live)
    (hl_kill : Γ_l.live ⊆ (Γ_out.kill {γ}).live)
    (heop : EvalOp D Δ (Γ_l.freshBelow γ) Ω op (.fnPtr f τs_v τ_fn τ_fn_0) Ω₁)
    (hcaller : OutcomeCallerFrame (Γ_l.freshBelow γ).live
      (CallOutputValue D Δ (Γ_l.freshBelow γ) ν f lγ τs_i)
      (CallerFacts D Δ (Γ_l.freshBelow γ) Ω₁) Ω₁ (.state .unit Γ_out Ωr))
    (hir : Env.SimInvariant D Δ Γ_out [] Ωr) (hdecl : D.HasFunDecl f f_d)
    (hlγ : ∀ α ∈ lγ, BC.LftLive (Γ_bc.freshBelow γ) α) (hτsym : ∀ τ ∈ τs_i, τ.symbolicIds = ∅)
    (hinst : τs_i = τs_v.map
      (fun x => BC.Ty.replaceDead (Γ_bc.freshBelow γ) γ (BC.Ty.substLifetimes ρ x)))
    {τ_out : BC.Ty}
    (hsigF : BC.SubtypeM D Δ.toBC (Γ_bc.freshBelow γ) ∅ .fnptr
      (BC.Ty.substFunDecl f_d lγ τs_i f_d.output) τ_out)
    (hwout : τ_out.WellFormed D Δ.toBC) (hliveout : τ_out.LiveLifetimes Γ_bc)
    (hup : ∀ c ∈ Ωr.upConstraints, c.longer ∈ (Γ_out.kill {γ}).live) :
    Env.VisibleHiddenProtIfHard D Δ (Γ_out.kill {γ}) Ωr := fun _ =>
  callPtr_visibleHiddenProtAll_m395A hD hi hγ_bc hbc_kill hl_kill heop hcaller hir hdecl hlγ hτsym
    hinst hsigF hwout hliveout hup

end BorrowCheck.LLBCA.Call

end
