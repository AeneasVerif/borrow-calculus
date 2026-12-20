module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PathElemCases
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HeldKits
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Cleanup
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.Stage7Fields
public import BorrowCheck.LLBCA.Proofs.Sim.Call.R2cKitB
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.KitE2Call
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksCorr208
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.SimInvariantRes
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitOuter
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterLandingTransport98

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem substEnv_lookupVar (σ : BC.Subst) (Ω : BC.Env) (x : String) :
    (substEnv σ Ω).lookupVar x = (Ω.lookupVar x).map (BC.Ty.subst σ) := by
  cases Ω with
  | mk bs =>
      induction bs with
      | nil => simp [substEnv, BC.Env.lookupVar]
      | cons p bs ih =>
          obtain ⟨y, τ⟩ := p
          by_cases hxy : x = y
          · simp [substEnv, BC.Env.lookupVar, hxy]
          · simpa [substEnv, BC.Env.lookupVar, hxy] using ih

theorem lookupVar_cons (b : Binder) (v : Value) (Ω : Env) (x : String) :
    (Env.mk (.binding b v :: Ω.elems) Ω.upConstraints).lookupVar x =
      if b = .named x then some v else Ω.lookupVar x := by
  change (((b, v) :: Ω.curFrame.bindings).findIdx? (fun p => p.1 == .named x)).bind
      (fun i => (((b, v) :: Ω.bindings)[i]?).map Prod.snd) =
    if b = .named x then some v else
      (Ω.curFrame.bindings.findIdx? (fun p => p.1 == .named x)).bind
        (fun i => (Ω.bindings[i]?).map Prod.snd)
  rw [List.findIdx?_cons]
  by_cases hb : b = .named x
  · simp [hb]
  · cases hf : Ω.curFrame.bindings.findIdx? (fun p => p.1 == .named x) with
    | none => simp [hb]
    | some i => simp [hb]

theorem lookupVar_toBC (Ω : Env) (x : String) :
    Ω.toBC.lookupVar x = (Ω.lookupVar x).map Value.toBC := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil =>
          simp [Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
            BC.Env.lookupVar, Env.lookupVar, Env.findVarPos]
      | cons e es ih =>
          cases e with
          | frame =>
              simp [Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
                BC.Env.lookupVar, Env.lookupVar, Env.findVarPos]
          | binding b v =>
              rw [lookupVar_cons (Ω := Env.mk es U)]
              cases b with
              | anon =>
                  simpa [Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
                    BC.Env.lookupVar] using ih
              | named y =>
                  by_cases hxy : x = y
                  · simp [Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
                      BC.Env.lookupVar, hxy]
                  · simpa [Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
                      BC.Env.lookupVar, hxy, Ne.symm hxy] using ih

theorem named_root_of_toBC_lookup {Ω : Env} {x : String} {τ : BC.Ty}
    (h : Ω.toBC.lookupVar x = some τ) :
    ∃ i v, Ω.findVarPos x = some i ∧ Ω.bindings[i]? = some (.named x, v) ∧
      Ω.lookup i = some v ∧ v.toBC = τ ∧ i < Ω.curFrame.bindings.length := by
  rw [lookupVar_toBC] at h
  obtain ⟨v, hv, ht⟩ := Option.map_eq_some_iff.mp h
  cases hf : Ω.findVarPos x with
  | none => simp only [Env.lookupVar, hf, Option.bind_none, reduceCtorEq] at hv
  | some i =>
      have hl : Ω.lookup i = some v := by simpa only [Env.lookupVar, hf, Option.bind_some] using hv
      obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hl
      have hn := Env.binder_of_findVarPos hf hp
      have hi : i < Ω.curFrame.bindings.length :=
        (List.findIdx?_eq_some_iff_getElem.mp hf).1
      obtain ⟨b, w⟩ := p
      simp only at he hn
      subst b; subst w
      exact ⟨i, v, rfl, hp, hl, ht, hi⟩

theorem bc_lookupVar_resolve {Ω : BC.Env} {x : String} {τ : BC.Ty}
    (h : Ω.lookupVar x = some τ) :
    ∃ i, Ω.pos x = some i ∧ Ω.bindings[i]? = some (x, τ) := by
  cases Ω with
  | mk bs =>
      induction bs with
      | nil => simp [BC.Env.lookupVar] at h
      | cons p bs ih =>
          obtain ⟨y, υ⟩ := p
          by_cases hxy : x = y
          · subst y
            have hv : υ = τ := by simpa [BC.Env.lookupVar] using h
            subst υ
            exact ⟨0, by simp [BC.Env.pos, List.findIdx?_cons], rfl⟩
          · have ht : (BC.Env.mk bs).lookupVar x = some τ := by
              simpa [BC.Env.lookupVar, hxy] using h
            obtain ⟨i, hf, hi⟩ := ih ht
            refine ⟨i + 1, ?_, by simpa using hi⟩
            simp only [BC.Env.pos] at hf
            simp [BC.Env.pos, List.findIdx?_cons, Ne.symm hxy, hf]

theorem findVarPos_cons (b : Binder) (v : Value) (Ω : Env) (x : String) :
    (Env.mk (.binding b v :: Ω.elems) Ω.upConstraints).findVarPos x =
      if b == .named x then some 0 else (Ω.findVarPos x).map (· + 1) := by
  change ((b, v) :: Ω.curFrame.bindings).findIdx? _ = _
  rw [List.findIdx?_cons]
  rfl

theorem findVarPos_update (Ω : Env) (i : Nat) (v : Value) (x : String) :
    (Ω.update i v).findVarPos x = Ω.findVarPos x := by
  cases Ω with
  | mk es U =>
      induction es generalizing i with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b w =>
              cases i with
              | zero => rfl
              | succ i =>
                  change (Env.mk (.binding b w :: ((Env.mk es U).update i v).elems)
                      ((Env.mk es U).update i v).upConstraints).findVarPos x =
                    (Env.mk (.binding b w :: es) U).findVarPos x
                  rw [findVarPos_cons (Ω := (Env.mk es U).update i v),
                    findVarPos_cons (Ω := Env.mk es U), ih]

/-- Expose the actual resolution facts of the named-root retargeting
construction, so its subsequent move can use exactly the written value. -/
theorem widen_named_root_resolved {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {x : String} {τ τ' : BC.Ty}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlookup : Ω.toBC.lookupVar x = some τ)
    (hsub : BC.Subtype D Δ.toBC Γ ∅ τ τ') (hvalid : τ'.ValidLifetimes Γ)
    (hup_τ' : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) →
      β ∉ τ'.lifetimes) :
    ∃ (i j : Nat) (old out : Value) (Ω' : Env),
      Ω.toBC.bindings[j]? = some (x, τ) ∧
      Ω.findVarPos x = some i ∧ Ω.lookup i = some old ∧
      Ω.toBC.pos x = some j ∧
      Place Γ Ω ⟨x, []⟩ .mut old ⟨i, []⟩ ∧
      old.toBC = τ ∧ Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet old out ∧ out.toBC = τ' ∧
      EnvWrite Ω ⟨i, []⟩ out Ω' ∧ Ω'.toBC = Ω.toBC.update j τ' ∧
      Env.SimInvariant D Δ Γ [] Ω' := by
  obtain ⟨i, old, hfind, hget, hlook, htoEq, hi⟩ := named_root_of_toBC_lookup hlookup
  obtain ⟨j, hfindBC, hgetBC⟩ := bc_lookupVar_resolve hlookup
  have hlookBC : Ω.toBC.lookup j = some τ := by simp [BC.Env.lookup, hgetBC]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hread : EnvRead Ω ⟨i, []⟩ old := .base hlook (.base rfl rfl)
  have hwt := hwf.bindingsWf (.named x, old) (List.mem_of_getElem? hget)
  have hhw : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hc₀ : old.toBC.Closed := hwt.toBC_closed
  have hsubH : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ old.toBC τ' :=
    BC.Subtype.hctx_of_not_mem hwf.declsWf
      (fun a ha ht => hhw.not_mem_named (List.mem_of_getElem? hget) a ht ha)
      (fun a ha ht => hhw.not_live a ha (BC.Ty.lifetimes_allLive hvalid a ht))
      hwt.toBC hc₀ ((BorrowCheck.BC.Subtype.closed_iff hwf.declsWf (htoEq ▸ hsub)).mp hc₀)
      (htoEq ▸ hsub)
  obtain ⟨out, hs, ht, hal, hwtOut, hml, hmb, hsb, hresk, hac, hff, hvk⟩ :=
    BorrowCheck.LLBCA.BC.Subtype.retargetValueResFfkVk hsubH (Ω := Ω) rfl
      (Value.AllValidLifetimes.hctx_iff.mpr (hwf.allLive_of_envRead hread)) hwt
      (hwf.mutBorrowLinked_hctx_of_envRead hread)
      (hwf.sharedBorrowLinked_hctx_of_envRead hread) hread.loanSet_subset
      (BC.Ty.ValidLifetimes.monoLive (fun _ h => BC.LftLive.hctx h) hvalid)
      hwf.declsWf (hread.hiddenLive_hctx _)
      (hhw.2.2.2 _ _ (List.mem_of_getElem? hget)).anchorsDead
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs hal hwtOut hmb hsb hac
  have hclosed : Ω.ClosedCycles := by
    have hc : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at hc
  obtain ⟨hhid', hval, hhw'⟩ := RetargetedBindings.hiddenWf_selfref hhw hb
  have hview' : ∀ y v', (BC.Binder.named y, v') ∈ (Ω.update i out).bindings →
      ∀ a ∈ v'.toBC.lifetimes, a ∉ Ω.hidden := fun y v' hm a ha hh =>
    (Env.update_namedView hhw hget fun a ha hh =>
      hhw.not_live a hh (BC.Ty.lifetimes_allLive hvalid a (ht ▸ ha)))
      y v' hm a ha hh
  have hhw' := hhw' (Env.update_namedView hhw hget fun a ha hh =>
    hhw.not_live a hh (BC.Ty.lifetimes_allLive hvalid a (ht ▸ ha)))
  obtain ⟨hrest, hder⟩ := Env.update_residualOn hget hff hresk
  have hout : ∀ j, Ω.curFrame.bindings.length ≤ j → (Ω.update i out).bindings[j]? = Ω.bindings[j]? :=
    fun j hj => hrest j fun hm => by
      rw [Finset.mem_singleton.mp hm] at hj
      omega
  have hdo : Env.OuterProtForms D Δ Γ (Ω.update i out) :=
    Env.OuterProtForms.of_outerSame
      (by simpa only [Env.consAnonList_nil] using hinv.outerProtForms)
      (Env.curFrame_bindings_length_update Ω i out) hout
      (fun a => by rw [hb.hidden_eq]) (fun p => by rw [hb.anchors_eq])
  have hland := hinv.outerSame_m197A (Env.curFrame_bindings_length_update Ω i out) hout
    (fun a => by rw [hb.hidden_eq]) (fun p => by rw [hb.anchors_eq])
  have hup' : Env.UpWf Γ (Ω.update i out) := by
    have hup₀ : Env.UpWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.upWf
    refine ⟨fun c hc => ?_, fun c hc β hle y v hm => ?_, fun β hβ c hc hr => ?_⟩
    · have hc₀ : c ∈ Ω.upConstraints := by simpa [Env.upConstraints_update] using hc
      exact ⟨by rw [hb.hidden_eq]; exact (hup₀.1 c hc₀).1, (hup₀.1 c hc₀).2⟩
    · have hc₀ : c ∈ Ω.upConstraints := by simpa [Env.upConstraints_update] using hc
      rw [Env.bindings_update Ω i out hget] at hm
      rcases List.mem_or_eq_of_mem_set hm with hm₀ | heq
      · exact hup₀.2.1 c hc₀ β hle y v hm₀
      · injection heq with _ hvo
        subst hvo
        rw [ht]
        exact hup_τ' c hc₀ β hle
    · have hc₀ : c ∈ Ω.upConstraints := by simpa [Env.upConstraints_update] using hc
      exact hup₀.2.2 β hβ c hc₀
        (Env.reach_mono_of_anchors subset_rfl (fun p hp => by rwa [hb.anchors_eq] at hp) hr)
  have hinv' := hb.simInvariant_of_sim_resOnO hwf.declsWf hinv hhid' hval hhw'
    (.of_outFrames fun _ hp => by rwa [Env.outFrames_bindings_update_of_lt Ω _ _ hi] at hp)
    (Env.curFrame_bindings_length_update Ω i out)
    (Env.OuterRevealedCovered.envWrite_of_lt_hctx (Ω := Ω) (π := ⟨i, []⟩) hinv.outerRevealedCovered
      (.base hlook (.base rfl rfl) rfl) hi (fun a => by
        simp only [hb.hidden_eq]) hb.hctx_eq) (BindingsResKept.update hget hresk)
    (BindingsViewKept.update hget hvk) hview' {i} hrest hder
    (.of_curFrame (Env.curFrame_bindings_length_update Ω i out)
      fun j hj => (Finset.mem_singleton.mp hj) ▸ hi) hdo
    (hp3f := fun _ => hland.1) (hplf := fun _ => hland.2)
    (hksf := fun _ => Env.SimKitKS.of_outerSame hinv (Env.curFrame_bindings_length_update Ω i out)
      hout (fun a => by rw [hb.hidden_eq]) (fun p => by rw [hb.anchors_eq]))
    (houf := fun _ => hinv.outerUnexposed_outerSame_m248B
      (Env.curFrame_bindings_length_update Ω i out) hout (fun p => by rw [hb.anchors_eq]))
    (hnff := fun _ => hinv.outerNFSyn_outerSame_m354A (Env.curFrame_bindings_length_update Ω i out)
      hout (fun a => by rw [hb.hidden_eq]) (fun p => by rw [hb.anchors_eq]))
    (hmbf := fun _ => hinv.outerMbSyn_outerSame_m367B (Env.curFrame_bindings_length_update Ω i out)
      hout (fun a => by rw [hb.hidden_eq]) (fun p => by rw [hb.anchors_eq]))
    hup' (Env.upConstraints_update Ω i out)
  have hplace : Place Γ Ω ⟨x, []⟩ .mut old ⟨i, []⟩ :=
    .base hfind hlook (.base rfl rfl)
  have haccess : BC.Env.PlaceProj Γ Ω.toBC ⟨x, []⟩ .mut τ ⟨j, []⟩ :=
    .baseOld hfindBC hlookBC (.baseOld rfl rfl rfl) rfl
  have hwrite : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hlook (.base rfl rfl) rfl
  have hwriteBC : BC.Env.Write Ω.toBC ⟨j, []⟩ τ' (Ω.toBC.update j τ') :=
    .baseOld hlookBC (.emptyOld rfl rfl) rfl
  have himage := envWrite_toBC hplace haccess hwrite hwriteBC ht hclosed
    (.nil_of_lookup hlook) (fun _ _ => .nil rfl)
  exact ⟨i, j, old, out, Ω.update i out, hgetBC, hfind, hlook, hfindBC, hplace, htoEq, hs, ht, hwrite,
    himage, hinv'⟩

/-- Widen the actual named root with a fresh-linked value and an exact BC
update, preserving the strict invariant and counted acyclicity. No backwards
subtype premise for arbitrary nested view updates is needed at a root. -/
theorem widen_named_root {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {x : String} {τ τ' : BC.Ty}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlookup : Ω.toBC.lookupVar x = some τ)
    (hsub : BC.Subtype D Δ.toBC Γ ∅ τ τ') (hvalid : τ'.ValidLifetimes Γ)
    (hup_τ' : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) →
      β ∉ τ'.lifetimes) :
    ∃ (i j : Nat) (old out : Value) (Ω' : Env),
      Ω.toBC.bindings[j]? = some (x, τ) ∧
      Place Γ Ω ⟨x, []⟩ .mut old ⟨i, []⟩ ∧
      old.toBC = τ ∧ Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet old out ∧ out.toBC = τ' ∧
      EnvWrite Ω ⟨i, []⟩ out Ω' ∧ Ω'.toBC = Ω.toBC.update j τ' ∧
      Env.SimInvariant D Δ Γ [] Ω' := by
  obtain ⟨i, j, old, out, Ω', hg, _, _, _, hp, ht, hs, ht', hw, he, hi⟩ :=
    widen_named_root_resolved hinv hlookup hsub hvalid hup_τ'
  exact ⟨i, j, old, out, Ω', hg, hp, ht, hs, ht', hw, he, hi⟩

/-- **The promise kit after moving a named binding of the current frame out to the held stack**
    (K11″ K-KIT, the return's output move): the binding becomes `⊥` (no mutable borrow), the other
    named bindings stay, outside the current frame if they were; the moved value's promises are
    those of the named binding (hidden subjects); the hidden lifetimes and anchor pairs are kept. -/
theorem Env.SimKitPL.moveOut_pk {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String}
    {out : Value} {τ : BC.Ty} (h : Env.PromiseLandedInv D Γ (Env.consAnonList [] Ω))
    (hb : Ω.bindings[i]? = some (.named x, out))
    (hH : ∀ a, a ∈ (Env.consAnonList [out] (Ω.update i (.bot none τ))).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList [out] (Ω.update i (.bot none τ))).anchors ↔
      p ∈ Ω.anchors) :
    Env.SimKitPL D Γ [out] (Ω.update i (.bot none τ)) := by
  have hC : ∀ a, Env.chain (Env.consAnonList [] Ω) a ⊆
      Env.chain (Env.consAnonList [out] (Ω.update i (.bot none τ))) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbu := Env.bindings_update Ω i (.bot none τ) hb
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hb).1
  refine ⟨fun j y root S ℓ α₀ α τ_p_0 τ_p w X a hbj hr hsub hexp hl ha => ?_,
    fun k v S ℓ α₀ α τ_p_0 τ_p w X a hk hr hsub hexp hl ha => ?_⟩
  · cases j with
    | zero => simp [Env.consAnonList, Env.bindings_consAnon] at hbj
    | succ j =>
        simp only [Env.consAnonList, Env.bindings_consAnon, List.getElem?_cons_succ, hbu] at hbj
        by_cases hji : j = i
        · subst hji
          rw [List.getElem?_set_self hlt] at hbj
          simp only [Option.some.injEq, Prod.mk.injEq] at hbj
          obtain ⟨-, rfl⟩ := hbj
          cases S with
          | nil => cases hr.det (.base rfl rfl)
          | cons e S =>
              obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
              cases e with
              | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt] at hc
        · rw [List.getElem?_set_ne (Ne.symm hji)] at hbj
          refine (h j y root S ℓ α₀ α τ_p_0 τ_p w X a hbj hr ?_ hexp hl ?_).of_chain (hC a)
          · rcases hsub with (hh | ⟨b, hbα, hbh⟩) | ⟨hj, h'⟩
            · exact .inl (.inl ((hH _).mp hh))
            · exact .inl (.inr ⟨b, hbα, (hH _).mp hbh⟩)
            · refine .inr ⟨?_, h'⟩
              simp only [Env.consAnonList, Env.curFrame_consAnon, Env.bindings_consAnon,
                List.length_cons, Env.curFrame_bindings_length_update] at hj ⊢
              omega
          · rcases ha with hh | ⟨hj, hf⟩
            · exact .inl ((hH _).mp hh)
            · refine .inr ⟨?_, hf⟩
              simp only [Env.consAnonList, Env.curFrame_consAnon, Env.bindings_consAnon,
                List.length_cons, Env.curFrame_bindings_length_update] at hj ⊢
              omega
  · cases k with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        have hsub' : Env.PromiseSubject Γ (Env.consAnonList [] Ω) i α₀ α := by
          rcases hsub with hh | ⟨b, hbα, hbh⟩
          · exact .inl (.inl ((hH _).mp hh))
          · exact .inl (.inr ⟨b, hbα, (hH _).mp hbh⟩)
        exact (h i x _ S ℓ α₀ α τ_p_0 τ_p w X a hb hr hsub' hexp hl
          (.inl ((hH a).mp ha))).of_chain (hC a)
    | succ k => simp at hk

/-- Move this exact named root, retaining it in the held prefix until the
caller's destination write. The runtime and BC positions need not coincide. -/
theorem move_named_root {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {x : String} {i j : Nat} {out : Value} {τ : BC.Ty}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfind : Ω.findVarPos x = some i) (hlook : Ω.lookup i = some out)
    (hfindBC : Ω.toBC.pos x = some j) (hlookBC : Ω.toBC.lookup j = some τ)
    (hto : out.toBC = τ) (hmv : τ.Moveable D Δ.toBC) :
    EvalOp D Δ Γ Ω (.move ⟨x, []⟩) out (Ω.update i (.bot none τ)) ∧
    Env.SimInvariant D Δ Γ [out] (Ω.update i (.bot none τ)) ∧
    (Ω.update i (.bot none τ)).toBC = Ω.toBC.update j (.bot τ) ∧
    Env.HeldPinned Γ [out] (Ω.update i (.bot none τ)) ∧
    Env.HeldPinned2 Γ [out] (Ω.update i (.bot none τ)) := by
  have hw : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := by
    have hc : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at hc
  have hpl : Place Γ Ω ⟨x, []⟩ .mut out ⟨i, []⟩ :=
    .base hfind hlook (.base rfl rfl)
  have hr : EnvRead Ω ⟨i, []⟩ out := .base hlook (.base rfl rfl)
  have hanc : out.AnchorsHidden := by
    obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
    have hh : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.hiddenWf
    exact hh.2.2.2 b out hmem
  have hmoveable := toBC_moveable hw hw.tyVarsWf.move hclosed
    (place_outsideCycleContent hclosed hpl) hr
    (place_wellFormed_hctx hw.bindingsWf hclosed hpl hw.declsWf)
    (Value.AllValidLifetimes.hctx_iff.mpr (hw.allLive_of_envRead hr)) hanc
    hto hmv
    (fun η hη => (Env.hctx_live_mem_iff _ _ η).2 (Or.inr (hr.hidden_subset η hη)))
  have hwr : EnvWrite Ω ⟨i, []⟩ (.bot none τ) (Ω.update i (.bot none τ)) :=
    .base hlook (.base rfl rfl) rfl
  have hu : Ω.UnfoldedPath ⟨i, []⟩ := fun _ _ => .nil rfl
  have hmut : Ω.MutablePath ⟨i, []⟩ out := by
    intro root hl
    have he := Option.some.inj (hl.symm.trans hlook)
    subst root
    exact .base rfl rfl
  have hacc : BC.Env.PlaceProj Γ Ω.toBC ⟨x, []⟩ .mut τ ⟨j, []⟩ :=
    .baseOld hfindBC hlookBC (.baseOld rfl rfl rfl) rfl
  have hwrBC : BC.Env.Write Ω.toBC ⟨j, []⟩ (.bot τ) (Ω.toBC.update j (.bot τ)) :=
    .baseOld hlookBC (.emptyOld rfl rfl) rfl
  have hcompat : CompatType D out τ := by
    simp only [CompatType, hto]
    exact .refl
  have hwτ : τ.WellFormed D Δ.toBC := by
    rw [← hto]
    exact ((place_wellFormed_hctx hw.bindingsWf hclosed hpl hw.declsWf).weak hw.declsWf).toBCWF
  have hvis := Env.visiblePath_of_mutable (π := ⟨i, []⟩) hfind hmut hu (by simp)
  have hsel := Env.selfrefFields_move hr hwr hvis
    ⟨hinv.hiddenPinned, hinv.pinnedLinks, hinv.frozenKillSteps⟩
  have hheld : Env.HeldPinned Γ [out] (Ω.update i (.bot none τ)) :=
    Env.heldPinned_moveOut hr hwr hvis rfl hinv.hiddenPinned
  have hheld2 : Env.HeldPinned2 Γ [out] (Ω.update i (.bot none τ)) := by
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    have hh : ∀ a, a ∈ (Env.consAnon u (Ω.update i (.bot none τ))).hidden ↔ a ∈ Ω.hidden :=
      fun a => Env.mem_hidden_move hlook (.base rfl rfl) (.base rfl rfl)
        (by simp only [Value.hidden]) a
    exact Env.pinned2In_moveOut
      (by simpa only [Env.consAnonList_nil] using hinv.hiddenPinned2.real) hr hvis
      (fun _ _ hb => UnfoldedClean.of_wellFormed hw.declsWf
        (hw.bindingsWf _ (List.mem_of_getElem? hb))) hh
      (Env.anchors_movePlace hr hwr rfl)
  refine ⟨.move rfl hpl hmoveable hcompat hwr, ?_, ?_, hheld, hheld2⟩
  · have hhw : Env.HiddenWf Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenWf
    have hvf₀ : Env.VarPayloadsFrozen Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.varFrozen
    have hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList [out] (Ω.update i (.bot none τ))) :=
      (hvf₀.update hlook (by simp [Call.varPayloads])).consAnon (hvf₀.read hr)
    have hp2T : Env.HiddenPinned2W Γ (Env.consAnonList [out] (Ω.update i (.bot none τ))) :=
      (show Env.HiddenPinned2W Γ Ω by simpa only [Env.consAnonList_nil] using
        hinv.hiddenPinned2).of_named
        (fun x root hm => by
          simp only [Env.consAnonList, Env.bindings_consAnon, List.mem_cons, Prod.mk.injEq,
            reduceCtorEq, false_and, false_or] at hm
          exact Env.named_of_update (fun _ _ _ _ _ _ _ => Value.not_read_mutBorrow_bot) hm)
        (fun a ha => (Env.mem_hidden_movePlace hr hwr rfl rfl a).mp ha)
        (fun a ha => (Env.mem_hidden_movePlace hr hwr rfl rfl a).mpr ha)
        (fun p hp => (Env.anchors_movePlace hr hwr rfl p).mpr hp) subset_rfl
    have hwfT : Env.WellFormedAndLive D Δ Γ (Env.consAnonList [out] (Ω.update i (.bot none τ))) :=
      wf_move_relocate hw hto (.reflOld rfl) hwτ hwr hu hmut (by simp)
    have hkT : Env.SimKitB D Δ Γ (Env.consAnonList [out] (Ω.update i (.bot none τ))) :=
      Env.SimKitB.movePush (Ω₀ := Ω) (u := out) (by simpa only [Env.consAnonList_nil] using hinv.kitB)
        hr hwr hvis (Env.mem_hidden_movePlace hr hwr rfl rfl)
        (Env.anchors_movePlace hr hwr rfl) (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
        (fun _ _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ _ _ h => by cases h) (.inl rfl)
    /- The kit of the target (no bridge): `dead_forms` is state-local (the held output is a named
       binding of the source, so it names no hidden lifetime, `hidden_wf`); the subjects of
       `dead_forms_outer` and `pinned_dead_forms` are those of the source
       (`Env.e2Corr_writeHead_cE2`). -/
    obtain ⟨xr, rootr, hbr, -⟩ := id hvis
    have hrr : rootr = out := by
      have h₁ : Ω.lookup i = some rootr := by simp [Env.lookup, hbr]
      exact Option.some.inj (h₁.symm.trans hlook)
    rw [hrr] at hbr
    have hHm := Env.mem_hidden_movePlace hr hwr rfl rfl
    have hAm := Env.anchors_movePlace hr hwr rfl
    have hcorr := Env.e2Corr_writeHead_cE2 (E := Ω) (o := 0) (h' := out) (P := [])
      (fun j => rfl) rfl hbr (Env.lt_curFrame_length_of_findVarPos hfind) (.base rfl rfl)
      (Value.visibleAlong_nil _) (fun α₀ => Env.chain_congr_perm hHm hAm α₀)
      ⟨i, _, out, [], hbr, .base rfl rfl, Value.visibleAlong_nil _⟩
      (.inr fun _ _ _ _ _ _ => Value.not_read_mutBorrow_bot)
    have hE2 := Env.DeadFormsOuter.of_perm_w2 (Γ := Γ) (D := D) (Δ := Δ)
      (by simpa only [Env.consAnonList_nil] using hinv.deadFormsOuter) hHm hAm hcorr
    have hhwT : Env.HiddenWf Γ (Env.consAnonList [out] (Ω.update i (.bot none τ))) := by
      simpa only [Env.consAnonList] using
        hhw.writePlace_selfref hr (hpl.cycleFreePath hclosed) (by simp) hwr
          (by simp only [Value.hidden, List.nil_append, List.Perm.refl])
          (fun h => ⟨trivial, h⟩) (by simp [Value.toBC, BC.Ty.lifetimes])
    /- The stored landing clauses (round m98I, LL-HS/EC): the frames below the current one are
       untouched by the move-out; the moved value is a held value of the current frame, whose
       landing clauses are derived, not stored. -/
    have hlo₀ : Env.LoansLandedOuter D Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter
    have hplo₀ : Env.PromiseLandedOuter D Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.promiseLandedOuter
    have hshift := Env.outer_consAnon_update_nil_tuD (a := out) (n := .bot none τ)
      (Env.lt_curFrame_length_of_findVarPos hfind)
    have hlo : Env.LoansLandedOuter D Γ (Env.consAnonList [out] (Ω.update i (.bot none τ))) :=
      hlo₀.of_shiftEq_m98I hshift hHm fun p hp => (hAm p).mpr hp
    have hplo : Env.PromiseLandedOuter D Γ (Env.consAnonList [out] (Ω.update i (.bot none τ))) :=
      hplo₀.of_shiftEq_m98I hshift hHm fun p hp => (hAm p).mpr hp
    have hks : Env.SimKitKS D Δ Γ [out] (Ω.update i (.bot none τ)) :=
      Env.SimKitKS.of_outer_tuD (held := []) hinv.kitKS_tuD
        (Env.outer_consAnon_update_nil_tuD (Env.lt_curFrame_length_of_findVarPos hfind)) hHm hAm
    /- F‴ₕ (round m208A): the root is moved out (`Env.fksCorr_writeHead_m208A` at `P = []`). -/
    have hfvaT : Env.FksViewHidUnprot_m112D D Δ Γ
        (Env.consAnonList [out] (Ω.update i (.bot none τ))) :=
      (show Env.FksViewHidUnprot_m112D D Δ Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot).of_corr_m208A
        (by simpa only [Env.consAnonList_nil] using hinv.hiddenPinned) hhw hHm hAm
        (Env.fksCorr_writeHead_m208A (E := Ω) (o := 0) (h' := out) (P := [])
          (fun j => rfl) hbr (.base rfl rfl) (Value.visibleAlong_nil _)
          (fun α₀ => Env.chain_congr_perm hHm hAm α₀)
          (.inl ⟨i, _, out, [], hbr, .base rfl rfl, Value.visibleAlong_nil _⟩)
          (.inr fun _ _ _ _ _ _ _ h => absurd h Value.not_read_mutBorrow_bot))
    /- round m248B: `outer_unexposed` (the move-out writes in the current frame) -/
    have houT : Env.MembersUnexposed_m210C D Γ
        (Env.consAnonList [out] (Ω.update i (.bot none τ))) :=
      hinv.outerUnexposed.of_outFrames_anchors_m244B
        (by
          rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]
          exact hwr.outFrames_of_lt_kst (Env.lt_curFrame_length_of_findVarPos hfind))
        subset_rfl subset_rfl hAm
    /- round m354A: `outer_nf_syn` likewise -/
    have hnfT : Env.OuterNFSyn_m349I Γ (Env.consAnonList [out] (Ω.update i (.bot none τ))) :=
      hinv.outerNFSyn.of_outFramesIff_m354A
        (by
          rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]
          exact hwr.outFrames_of_lt_kst (Env.lt_curFrame_length_of_findVarPos hfind))
        subset_rfl hHm hAm
    have hmbT : Env.OuterMbSyn_m353I Γ (Env.consAnonList [out] (Ω.update i (.bot none τ))) :=
      hinv.outerMbSyn.of_outFramesIff_m367B
        (by
          rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]
          exact hwr.outFrames_of_lt_kst (Env.lt_curFrame_length_of_findVarPos hfind))
        subset_rfl hHm hAm
    refine Env.SimInvariant.PreFlip.toSimBO_m90I (hvf := hvf) (hk := hkT)
      (hkh := ⟨hkT.pmbAnchorsHidden, hkT.phiFoldExists, .of_deadFormsOuter hE2⟩)
      (hlo := hlo) (hplo := hplo)
      (hks := hks) (hfva := hfvaT) (hou := houT) (hnf := hnfT) (hmb := hmbT)
      /- round m418B: `rb_hidden_eq` (the output is moved out and held) -/
      (hrb := (show Env.RbHiddenEq Ω from hinv.rbNil_m418B).movePush hr hwr .botNone
        fun a ha => (Env.mem_hidden_movePlace hr hwr rfl rfl a).mp ha)
      (hhh := Env.HeldHiddenWf.single hhw (fun a ha => (Env.mem_hidden_movePlace hr hwr rfl rfl a).mp ha)
        (fun a ha => Or.inr (BC.EnvAccess.not_mem_hidden (held := []) hinv.hiddenWf hacc a
          (hto ▸ ha))))
      (hpin2V := (show Env.CurHiddenPinned2V Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V).writePush hwr
        (fun _ _ _ _ _ _ _ h => Value.not_read_mutBorrow_bot h) hHm hAm)
      (hhpin2V := fun u hu => by
        simp only [List.mem_singleton] at hu
        subst hu
        exact Env.pinned2VIn_moveOut
          (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V)
          hr hvis (Nat.not_le.mpr (Env.lt_curFrame_length_of_findVarPos hfind))
          (fun _ _ hb => UnfoldedClean.of_wellFormed hw.declsWf
            (hw.bindingsWf _ (List.mem_of_getElem? hb)))
          hHm hAm) ?_
    refine ⟨⟨hwfT,
      by
        rw [show Env.consAnonList [out] (Ω.update i (Value.bot none τ)) =
          Env.consAnon out (Ω.update i (Value.bot none τ)) from rfl,
          id (Env.hctx_movePlace Γ hr hwr rfl)]
        exact Env.AnonDroppable.write_place hinv.core.anonDroppable hpl hclosed hwr,
      (Env.OuterFramesFrozen.movePlace (Ω := Ω) hinv.core.outerFrozen.stored hpl hclosed
        hwr).toOuterFrozen (Env.hctx_frozen_le_of_eq (Env.hctx_movePlace Γ hr hwr rfl)), (Env.OuterAnchAtP_m160A.movePlace (Ω := Ω) hinv.core.outerAnch.stored hpl hclosed
        hwr).toStored (Env.hctx_frozen_le_of_eq (Env.hctx_movePlace Γ hr hwr rfl))⟩,
      ?_,
      Env.BorrowDepAcyclic.move_relocate hinv.borrowDepAcyclic hmut hwr, hhwT,
      hsel.1, hsel.2.1, hsel.2.2,
      (show Env.OuterRevealedCovered D Δ Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerRevealedCovered).of_outFrames_hctx
        (Ω' := Env.consAnonList [out] (Ω.update i (Value.bot none τ)))
        (fun q hq => by
          rw [Env.outFrames_consAnonList] at hq
          rwa [Env.outFrames_bindings_update_of_lt _ _ _
            (Env.lt_curFrame_length_of_findVarPos hfind)] at hq)
        (Env.mem_hidden_movePlace hr hwr rfl rfl)
        (id (Env.hctx_movePlace Γ hr hwr rfl)),
      Env.AnchorsContained.moveOut (show Env.AnchorsContained Γ Ω from hinv.anchorsContained)
        hr hwr trivial (fun _ => trivial) (Env.mem_hidden_movePlace hr hwr rfl rfl),
      hp2T,
      (show Env.AnchorsAcyclicW Ω by simpa only [Env.consAnonList_nil] using
        hinv.anchorsAcyclic).of_anchors fun p hp => (Env.anchors_movePlace hr hwr rfl p).mp hp,
      Env.FrozenKillSteps2W.ofReal (by
        simpa only [Env.consAnonList, List.length_singleton, Nat.zero_add] using
          (show Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω by
            simpa only [Env.consAnonList_nil, List.length_nil] using hinv.fks2).move hr hwr hvis
            (by simpa only [Env.consAnonList_nil] using hinv.hiddenPinned)),
      by
        have hup₀ : Env.UpWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.upWf
        have hU : (Env.consAnonList [out] (Ω.update i (.bot none τ))).upConstraints = Ω.upConstraints := by
          simp
        refine ⟨fun c hc => ?_, fun c hc β hle y v hm => ?_, fun β hβ c hc hr' => ?_⟩
        · have hc₀ : c ∈ Ω.upConstraints := hU ▸ hc
          exact ⟨List.mem_toFinset.mpr ((hHm c.shorter).mpr (List.mem_toFinset.mp (hup₀.1 c hc₀).1)),
            (hup₀.1 c hc₀).2⟩
        · have hc₀ : c ∈ Ω.upConstraints := hU ▸ hc
          simp only [Env.consAnonList, Env.bindings_consAnon, List.mem_cons, Prod.mk.injEq,
            reduceCtorEq, false_and, false_or] at hm
          rw [Env.bindings_update Ω i (.bot none τ) hbr] at hm
          rcases List.mem_or_eq_of_mem_set hm with hm₀ | heq
          · exact hup₀.2.1 c hc₀ β hle y v hm₀
          · injection heq with _ hvo
            subst hvo
            simp [Value.toBC, BC.Ty.lifetimes]
        · have hc₀ : c ∈ Ω.upConstraints := hU ▸ hc
          exact hup₀.2.2 β hβ c hc₀
            (Env.reach_mono_of_anchors subset_rfl (fun p hp => (hAm p).mp hp) hr')⟩
    exact Env.ClosedCycles.movePlace hclosed hpl hwr
      (Value.ClosedCycles.bot (by simp))
  · exact envWrite_toBC hpl hacc hwr hwrBC (by simp only [Value.toBC]) hclosed hmut hu

theorem widen_move_named_root {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {x : String} {τ τ' : BC.Ty}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlookup : Ω.toBC.lookupVar x = some τ)
    (hsub : BC.Subtype D Δ.toBC Γ ∅ τ τ')
    (hvalid : τ'.ValidLifetimes Γ) (hmv : τ'.Moveable D Δ.toBC)
    (hup_τ' : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) →
      β ∉ τ'.lifetimes) :
    ∃ (i j : Nat) (old out : Value) (Ω_w Ω_r : Env),
      Ω.toBC.bindings[j]? = some (x, τ) ∧
      Place Γ Ω ⟨x, []⟩ .mut old ⟨i, []⟩ ∧
      Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet old out ∧ out.toBC = τ' ∧
      EnvWrite Ω ⟨i, []⟩ out Ω_w ∧
      EvalOp D Δ Γ Ω_w (.move ⟨x, []⟩) out Ω_r ∧
      Env.SimInvariant D Δ Γ [out] Ω_r ∧
      Ω_r.toBC = Ω.toBC.update j (.bot τ') := by
  obtain ⟨i, j, old, out, Ω_w, hgetBC, hfind, hlook, hfindBC, hplace,
    hto, hs, ht, hwrite, himage, hinv_w⟩ :=
    widen_named_root_resolved hinv hlookup hsub hvalid hup_τ'
  have he : Ω_w = Ω.update i out :=
    EnvWrite.det hwrite (.base hlook (.base rfl rfl) rfl)
  subst Ω_w
  have hf := (findVarPos_update Ω i out x).trans hfind
  have hl := Env.lookup_update_self (t' := out) hlook
  have hlookup' : (Ω.update i out).toBC.lookupVar x = some τ' := by
    rw [lookupVar_toBC, Env.lookupVar, hf, Option.bind_some, hl, Option.map_some, ht]
  obtain ⟨k, hfBC, hgBC⟩ := bc_lookupVar_resolve hlookup'
  have hlBC : (Ω.update i out).toBC.lookup k = some τ' := by
    simp [BC.Env.lookup, hgBC]
  obtain ⟨hm, hi, _⟩ := move_named_root hinv_w hf hl hfBC hlBC ht hmv
  rw [Env.update_override] at hm hi
  have hlookBC : Ω.toBC.lookup j = some τ := by simp [BC.Env.lookup, hgetBC]
  have hacc : BC.Env.PlaceProj Γ Ω.toBC ⟨x, []⟩ .mut τ ⟨j, []⟩ :=
    .baseOld hfindBC hlookBC (.baseOld rfl rfl rfl) rfl
  have hfinal : EnvWrite Ω ⟨i, []⟩ (.bot none τ') (Ω.update i (.bot none τ')) :=
    .base hlook (.base rfl rfl) rfl
  have hfinalBC : BC.Env.Write Ω.toBC ⟨j, []⟩ (.bot τ') (Ω.toBC.update j (.bot τ')) :=
    .baseOld hlookBC (.emptyOld rfl rfl) rfl
  have hfinalImage := envWrite_toBC hplace hacc hfinal hfinalBC (by simp only [Value.toBC])
    hinv.closedCycles (.nil_of_lookup hlook) (fun _ _ => .nil rfl)
  exact ⟨i, j, old, out, Ω.update i out, Ω.update i (.bot none τ'),
    hgetBC, hplace, hs, ht, hwrite, hm, hi, hfinalImage⟩

end BorrowCheck.LLBCA.Call

end
