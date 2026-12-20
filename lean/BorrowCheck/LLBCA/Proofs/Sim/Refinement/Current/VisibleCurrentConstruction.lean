module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.OrdinaryBasesWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.VisibleSpinePreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsInvariant
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem CyclicReprList.set
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {vs : List Value}
    {i : Nat} {old new : Value} (hi : vs[i]? = some old) (h : CyclicRepr D Δ Γ old new) :
    CyclicReprList D Δ Γ vs (vs.set i new) := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst old
          exact ⟨h, .refl vs⟩
      | succ i => exact ⟨.refl v, ih hi⟩

theorem CyclicRepr.of_write
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target old new : Value} {Pi : PathElems}
    (hr : Read source Pi old) (h : CyclicRepr D Δ Γ old new)
    (hw : Write source Pi new target) : CyclicRepr D Δ Γ source target := by
  induction hw with
  | ifThenElse hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, ⟨∅, .refl⟩, ih (hr.after_child rfl) h⟩
  | base hp hout =>
      subst_vars
      have he := hr.det (.base rfl rfl)
      rw [← he]
      exact h
  | derefBox hv hp hout hw ih =>
      subst_vars
      exact ih (hr.after_child rfl) h
  | var hv hp hout hw ih | fakeMutLoan hv hp hout hw ih | bot hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, ih (hr.after_child rfl) h⟩
  | deadShrBorrow hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, ih (hr.after_child rfl) h⟩
  | deadMutBorrow hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, rfl, rfl, ih (hr.after_child rfl) h⟩
  | derefMutBorrow hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, rfl, rfl, ih (hr.after_child rfl) h⟩
  | pinnedMutBorrow hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ih (hr.after_child rfl) h⟩
  | virtualMutLoan hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, ViewExt.refl, ih (hr.after_child rfl) h⟩
  | cyclicMutBorrow hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ih (hr.after_child rfl) h⟩
  | shrLoan hv hp hout hw ih =>
      subst_vars
      exact ⟨.inl rfl, rfl, rfl, ih (hr.after_child rfl) h⟩
  | resLoan hv hp hout hw ih | cyclicResLoan hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, ViewExt.refl, ih (hr.after_child rfl) h⟩
  | activatedResLoan hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, .inl rfl, ih (hr.after_child rfl) h⟩
  | activatedResBorrow hv hp hout hw ih =>
      subst_vars
      exact ⟨rfl, .refl, ih (hr.after_child rfl) h⟩
  | fieldTuple hv hget hp hout hw ih =>
      subst_vars
      exact CyclicReprList.set hget (ih (hr.after_child (by simpa [Value.childAt] using hget)) h)
  | fieldAdt hv hget hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩,
        CyclicReprList.set hget (ih (hr.after_child (by simpa [Value.childAt] using hget)) h),
        rfl, fun _ => ⟨rfl, rfl⟩⟩
  | fieldVariants hv hget hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, ⟨∅, .refl⟩,
        CyclicReprList.set hget (ih (hr.after_child (by simpa [Value.childAt] using hget)) h)⟩

theorem VisibleViewSpine.write_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {source target : Value} {Pi : PathElems} {Α : BC.LftSet}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    (hD : D.WellFormed)
    (hs : VisibleViewSpine Ξ source Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hc : BC.SharedSubtype D Δ.toBC Γ τ' τ)
    (hnew : (Value.shrBorrow ℓ α₀ τ₀ α τ').WellFormed D Δ Γ ∅)
    (hw : Write source Pi (.shrBorrow ℓ α₀ τ₀ α τ') target)
    (hsrc : source.WellFormed D Δ Γ Α) : target.WellFormed D Δ Γ Α := by
  have hleaf : CyclicRepr D Δ Γ (.shrBorrow ℓ α₀ τ₀ α τ)
      (.shrBorrow ℓ α₀ τ₀ α τ') := ⟨rfl, rfl, rfl, rfl, hc⟩
  generalize heq : Value.shrBorrow ℓ α₀ τ₀ α τ' = new at hw
  induction hw generalizing Α with
  | ifThenElse hv hp hout hw ih => subst_vars; cases hs
  | pinnedMutBorrow hv hp hout hw ih => subst_vars; cases hs
  | base hp hout =>
      subst_vars
      exact hnew
  | derefBox hv hp hout hw ih =>
      subst_vars
      exact ih hs hsrc rfl
  | derefMutBorrow hv hp hout hw ih =>
      subst_vars
      dsimp only [VisibleViewSpine] at hs
      have hchild := ih hs hsrc.2.2.2.1 rfl
      have hrel := CyclicRepr.of_write hs.read hleaf hw
      exact ⟨hsrc.1, hrel.compatType hD hsrc.2.2.2.1 hchild hsrc.2.1, hsrc.2.2.1, hchild,
        hsrc.2.2.2.2⟩
  | shrLoan hv hp hout hw ih =>
      subst_vars
      exact ⟨hsrc.1, ih hs hsrc.2 rfl⟩
  | fakeMutLoan hv hp hout hw ih =>
      subst_vars
      exact ih hs.2 hsrc rfl
  | @resLoan source new target child child' res vis ℓ a₀ b₀ b a p f ts Pi Q hv hp hout hw ih =>
      subst_vars
      cases res with
      | false => cases hs
      | true =>
          dsimp only [VisibleViewSpine] at hs
          have hchild := ih hs hsrc.2.2.2.1 rfl
          have hrel := CyclicRepr.of_write hs.read hleaf hw
          refine ⟨hsrc.1, hsrc.2.1, hsrc.2.2.1, hchild,
            hrel.compatType hD hsrc.2.2.2.1 hchild hsrc.2.2.2.2.1,
            hsrc.2.2.2.2.2.1, hsrc.2.2.2.2.2.2.1, ?_, hsrc.2.2.2.2.2.2.2.2⟩
          intro hfalse
          cases hfalse
  | fieldTuple hv hget hp hout hw ih =>
      subst_vars
      obtain ⟨hi, hs⟩ := hs
      have he := (List.getElem?_eq_some_iff.mp hget).2
      have hfield := Values.WellFormed.get hsrc _ hi
      rw [he] at hs hfield
      exact Values.WellFormed.set hsrc hi (ih hs hfield rfl)
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i Pi Q hv hget hp hout hw ih =>
      subst_vars
      cases cons with
      | false => cases hs
      | true =>
          obtain ⟨hi, hs⟩ := hs
          have he := (List.getElem?_eq_some_iff.mp hget).2
          simp only [Value.WellFormed] at hsrc ⊢
          obtain ⟨T_d, hT, hshape, hαs, hτs, hbound, hcons, hnc, hlen, hcomp, htyped, hvals,
            hhead⟩ := hsrc
          have hfield := Values.WellFormed.get hvals i hi
          rw [he] at hs hfield
          have hchild := ih hs hfield rfl
          have hrel := CyclicRepr.of_write hs.read hleaf hw
          refine ⟨T_d, hT, hshape, hαs, hτs, hbound, hcons, hnc, by simpa using hlen, ?_,
            nofun, Values.WellFormed.set hvals hi hchild, hhead⟩
          intro k hk hk'
          have hk₀ : k < vs.length := by simpa using hk
          by_cases hki : k = i
          · subst k
            have hold := hcomp i hi hk'
            rw [he] at hold
            have hout := hrel.compatType hD hfield hchild hold
            simpa only [List.getElem_set_self] using hout
          · simpa [List.getElem_set, Ne.symm hki] using hcomp k hk₀ hk'
  | var hv hp hout hw ih
  | cyclicMutBorrow hv hp hout hw ih | virtualMutLoan hv hp hout hw ih | bot hv hp hout hw ih
  | deadShrBorrow hv hp hout hw ih | deadMutBorrow hv hp hout hw ih
  | activatedResLoan hv hp hout hw ih | activatedResBorrow hv hp hout hw ih
  | cyclicResLoan hv hp hout hw ih => subst_vars; cases hs
  | fieldVariants hv hget hp hout hw ih => subst_vars; cases hs

theorem WriteRead.nonempty_not_cycle
    {v w : Value} {Pi : PathElems} (h : WriteRead v Pi w) (hn : Pi ≠ []) :
    v.notCycleOwner ∧ v.notCycleTarget := by
  cases h with
  | ifThenElse hv hp hr => subst hv; trivial
  | base hp hv => exact (hn hp).elim
  | derefBox hv hp hr | derefMutBorrow hv hp hr | shrLoan hv hp hr
  | fakeMutLoan hv hp hr | resLoan hv hp hr | activatedResLoan hv hp hr
  | activatedResBorrow hv hp hr | virtualBottom hv hp hr
  | deadShrBorrow hv hp hr | deadMutBorrow hv hp hr
  | fieldTuple hv hi hp hr | fieldAdt hv hi hp hr | fieldVariants hv hi hp hr =>
      subst hv
      trivial

theorem WriteRead.shared_disjoint_cycle
    {v r : Value} {Pi Q : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ τ : BC.Ty} {α : Option Lifetime}
    (h : WriteRead v Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hr : Read v Q r) (hc : ¬ (r.notCycleOwner ∧ r.notCycleTarget)) :
    PathElems.Disjoint Pi Q := by
  constructor
  · rintro ⟨S, he⟩
    rw [← he] at hr
    obtain ⟨mid, hm, hs⟩ := hr.split
    cases hm.det h.toRead
    obtain ⟨hS, heq⟩ := hs.shrBorrow_eq
    subst r
    exact hc ⟨trivial, trivial⟩
  · rintro ⟨S, he⟩
    rw [← he] at h
    obtain ⟨mid, hm, hs⟩ := h.split
    cases hm.toRead.det hr
    cases S with
    | nil =>
        have heq := hs.toRead.det (.base rfl rfl)
        subst r
        exact hc ⟨trivial, trivial⟩
    | cons e S => exact hc (hs.nonempty_not_cycle (by simp))

/-- A visible SB-current write cannot change any cyclic endpoint or the
    retained payload at its owner. Pair typing is therefore reused exactly. -/
theorem VisibleViewSpine.write_cyclicPairs
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {source target : Value} {Pi : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    (hs : VisibleViewSpine Ξ source Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hrel : CyclicRepr D Δ Γ source target)
    (hw : Write source Pi (.shrBorrow ℓ α₀ τ₀ α τ') target)
    (hpairs : CyclicPairs D Δ Γ source) : CyclicPairs D Δ Γ target := by
  obtain ⟨leaf, hs', hleaf⟩ := hrel.visibleViewSpine hs
  cases hs'.read.det hw.readback
  have hback {Q r} (hr : Read target Q r)
      (hc : ¬ (r.notCycleOwner ∧ r.notCycleTarget)) : Read source Q r :=
    (hw.read_disjoint_value (hs'.toWriteRead.shared_disjoint_cycle hr hc)).mp hr
  have hfwd {Q r} (hr : Read source Q r)
      (hc : ¬ (r.notCycleOwner ∧ r.notCycleTarget)) : Read target Q r :=
    (hw.read_disjoint_value (hs.toWriteRead.shared_disjoint_cycle hr hc)).mpr hr
  constructor
  · intro Q vis k A β f ts hr
    have hr₀ := hback hr (by simp)
    obtain ⟨R, a, p₀, p, c₀, c, child, hb, ht⟩ := hpairs.1 hr₀
    exact ⟨R, a, p₀, p, c₀, c, child, hfwd hb (by simp), ht⟩
  · intro Q vis k A b₀ b f ts child hr
    have hr₀ := hback hr (by simp)
    obtain ⟨R, a, f₀', f', p, ts', hb, ht, hf⟩ := hpairs.2 hr₀
    exact ⟨R, a, f₀', f', p, ts', hfwd hb (by simp), ht, hf⟩

/-- The visible spine only crosses BC-visible positions, so the BC view of its endpoint
    contributes no lifetime beyond those of the BC view of its root. -/
theorem VisibleViewSpine.toBC_lifetimes_subset {Γ : BC.LftCtx} {w : Value} :
    ∀ {Pi : PathElems} {v : Value}, VisibleViewSpine Γ v Pi w →
      w.toBC.lifetimes ⊆ v.toBC.lifetimes := by
  intro Pi
  induction Pi with
  | nil =>
      intro v h
      simp only [VisibleViewSpine] at h
      subst h
      exact subset_refl _
  | cons e Pi ih =>
      intro v h x hx
      match v, e, h with
      | .box v, .deref, h =>
          have h' := ih h hx
          simpa only [Value.toBC, BC.Ty.lifetimes] using h'
      | .mutBorrow _ _ _ _ _ v, .deref, h =>
          have h' := ih h hx
          simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union]
          tauto
      | .shrLoan vis _ _ v, .loan, h =>
          have h' := ih h hx
          cases vis with
          | false => simpa only [Value.toBC] using h'
          | true =>
              simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union]
              tauto
      | .fakeMutLoan _ v, .loan, h =>
          have h' := ih h.2 hx
          simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union]
          tauto
      | .resLoan true _ _ _ _ v _ _ _ _ _, .loan, h =>
          have h' := ih h hx
          simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union]
          tauto
      | .tuple vs, .field f, ⟨hf, h⟩ =>
          have h' := ih h hx
          simp only [Value.toBC, BC.Ty.lifetimes]
          exact mem_foldl_union_lifetimes.mpr
            (Or.inr ⟨vs[f].toBC, List.mem_map.mpr ⟨vs[f], List.getElem_mem hf, rfl⟩, h'⟩)
      | .adt _ _ true _ _ vs _ _ _, .field f, ⟨hf, h⟩ =>
          have h' := ih h hx
          simp only [Value.toBC, BC.Ty.lifetimes]
          exact mem_foldl_union_lifetimes.mpr
            (Or.inr ⟨vs[f].toBC, List.mem_map.mpr ⟨vs[f], List.getElem_mem hf, rfl⟩, h'⟩)

theorem EnvWrite.visible_currentRefine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hclosed : Ω.ClosedCycles)
    (hfind : Ω.findVarPos x = some π.pos)
    (hborrow : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hspine : ∀ root, Ω.lookup π.pos = some root →
      VisibleViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hinitial : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ τ')
    (hcurrent : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ' τ)
    (hlive : τ'.ValidLifetimes Γ)
    (hlft : τ'.lifetimes ⊆ τ.lifetimes)
    (hwrite : EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ α τ') Ω')
    (hvf : Env.VarPayloadsFrozen Γ Ω) :
    Refine D Δ Γ Ω Ω' := by
  have hwold := Env.wellFormed_read_at hwf.bindingsWf hborrow hwf.declsWf
  have hwtype' : BC.Ty.WellFormed D Δ.toBC τ' := hinitial.wf_fwd hwf.declsWf hwold.2.2.1
  have hwnew : (Value.shrBorrow ℓ α₀ τ₀ α τ').WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
    ⟨hwold.1, hinitial, hwold.2.2.1, hwtype'⟩
  have halold := hwf.allLive_read_hctx hborrow
  have halnew : (Value.shrBorrow ℓ α₀ τ₀ α τ').AllValidLifetimes (Env.hctx Γ Ω) :=
    ⟨halold.1, halold.2.1, halold.2.2.1,
      BC.Ty.ValidLifetimes.monoLive (fun _ ha => (Env.hctx_live_mem_iff _ _ _).2 (.inl ha)) hlive⟩
  have hmbnew : (Value.shrBorrow ℓ α₀ τ₀ α τ').MutBorrowLinked D Δ
      (Env.hctx Γ Ω) Ω := by
    intro Q k β₀ β τ_p_0 τ_p c hr
    obtain ⟨hp, heq⟩ := hr.shrBorrow_eq
    cases heq
  have hsbnew : (Value.shrBorrow ℓ α₀ τ₀ α τ').SharedBorrowLinked D Δ
      (Env.hctx Γ Ω) Ω := by
    intro Q k β₀ σ₀ β σ hr
    obtain ⟨hp, heq⟩ := hr.shrBorrow_eq
    cases heq
    exact hwf.sbToSlH hborrow
  have hleaf : CyclicRepr D Δ (Env.hctx Γ Ω) (.shrBorrow ℓ α₀ τ₀ α τ)
      (.shrBorrow ℓ α₀ τ₀ α τ') := ⟨rfl, rfl, rfl, rfl, hcurrent⟩
  cases hwrite with
  | @base root out hlook hw hΩ =>
      subst Ω'
      obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
      simp only at heq
      subst old
      have hmem := List.mem_of_getElem? hget
      have hroot : EnvRead Ω ⟨π.pos, []⟩ root := .base hlook (.base rfl rfl)
      have hs := hspine root hlook
      have hrel := CyclicRepr.of_write hs.read hleaf hw
      have hwout := hs.write_wellFormed hwf.declsWf hcurrent hwnew hw (hwf.bindingsWf _ hmem)
      have halout := (hwf.allLive_read_hctx hroot).write hw halnew
      have hmbout : out.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
        hw.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hroot) hmbnew
      have hsbout : out.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
        hw.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hroot) hsbnew
      have hpairs := hs.write_cyclicPairs hrel hw
        (hwf.toWellFormed.cyclicPairs_of_closed hclosed hlook)
      have hrd : Read root π.projs (.shrBorrow ℓ α₀ τ₀ α τ) := by
        cases hborrow with
        | base hl hr =>
            obtain rfl := Option.some.inj (hl.symm.trans hlook)
            exact hr
      have hob := CyclicRepr.OrdinaryBases.of_write hrd hw
        (CyclicRepr.OrdinaryBases.shrBorrow (D := D) (Δ := Δ) (Γ := Env.hctx Γ Ω))
      have hinit : out.initLfts ⊆ root.initLfts := fun a ha => by
        rwa [hw.initLfts_congr hrd (by simp only [Value.initLfts])] at ha
      refine .step (.cyclic hlook hrel ?_ hpairs hob hinit
        (.base hlook (.base rfl rfl) rfl)
        (Write.spineFixed hw fun _ hr' => by
          cases hrd.det hr'
          exact Value.SpineFixed.shrBorrow_leaf)) (.refl rfl)
      refine ⟨b, root, hget, hwout, halout, hmbout, hsbout, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hAnon
        have hn := Env.binder_of_findVarPos hfind hget
        rw [hn] at hAnon
        cases hAnon
      · intro houter
        exact (Nat.not_le_of_gt (Env.lt_curFrame_length_of_findVarPos hfind) houter).elim
      · exact hw.hidden_eq fun r hr => by
          rw [← hrd.det hr]
          simp only [Value.hidden]
      · exact hw.anchorsHidden (by simp only [Value.AnchorsHidden]) (hhw.2.2.2 _ _ hmem)
      · intro y hy
        subst hy
        apply Finset.eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨hzh, hzo⟩ := Finset.mem_inter.mp hz
        rcases Finset.mem_union.mp (hw.toBC_lifetimes_subset hzo) with hzr | hzn
        · have h0 := hhw.2.2.1 y root hmem
          exact Finset.notMem_empty z (h0 ▸ Finset.mem_inter.mpr ⟨hzh, hzr⟩)
        · have h0 := hhw.2.2.1 y root hmem
          have hzn' : α = some z ∨ z ∈ τ'.lifetimes := by
            simpa [Value.toBC, BC.Ty.lifetimes] using hzn
          rcases hzn' with hα | hzl
          · have hzold : z ∈ (Value.shrBorrow ℓ α₀ τ₀ α τ).toBC.lifetimes := by
              simp [Value.toBC, BC.Ty.lifetimes, hα]
            exact Finset.notMem_empty z
              (h0 ▸ Finset.mem_inter.mpr ⟨hzh, hs.toBC_lifetimes_subset hzold⟩)
          · exact hhw.not_live z (List.mem_toFinset.mp hzh)
              (BC.Ty.lifetimes_allLive hlive z hzl)
      · intro P name w hr
        have hm := Call.read_var_mem_payloads hr
        rw [Write.varPayloads_eq_of_no_var hrd hw hs.toWriteRead.var_not_mem
          (by simp only [Call.varPayloads])] at hm
        exact hvf.read hroot w hm
      · intro z hzo
        rcases Finset.mem_union.mp (hw.toBC_lifetimes_subset hzo) with hzr | hzn
        · exact hzr
        · have hzn' : α = some z ∨ z ∈ τ'.lifetimes := by
            simpa [Value.toBC, BC.Ty.lifetimes] using hzn
          rcases hzn' with hα | hzl
          · exact hs.toBC_lifetimes_subset (by simp [Value.toBC, BC.Ty.lifetimes, hα])
          · exact hs.toBC_lifetimes_subset (by simp [Value.toBC, BC.Ty.lifetimes, hlft hzl])

/-- `Ty.PlaceProj.write_constructor_refinement` for any match target. -/
theorem _root_.BorrowCheck.BC.Ty.PlaceProj.write_target_refinement
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {source target τ_p τ_n : BC.Ty} {P : BC.Projs} {Pi : BC.PathElems} {k : BC.Capa}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    (ha : BC.Ty.PlaceProj Γ source P k τ_p Pi) (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hw : BC.Ty.Write source Pi τ_n target)
    (hl : source.ValidLifetimes Γ) (hwf : source.WellFormed D Δ) :
    BC.SharedSubtype D Δ Γ target source ∧ target.ValidLifetimes Γ := by
  have hleaf := ha.wellFormedWF hwf
  rcases htgt with ⟨αs, τs, rfl, rfl, hex⟩ | ⟨τs, W, υs, rfl, hlk, rfl⟩
  · obtain ⟨Td, hd, hlenα, hlenτ⟩ := (BC.Ty.WellFormedL.adt_iff.mp hleaf.toL).1
    obtain rfl := hT.unique hd
    exact ha.write_constructor_refinement hT hc (by simpa using hlenα.symm) hlenτ hex hw hl hwf
  · refine ha.write_shared_refinement (BC.SubtypeM.cons_to_variants_lookup hleaf hlk)
      (fun h => ?_) hw hl hwf
    rw [BC.Ty.ValidLifetimes_cons]
    exact BC.Ty.ValidLifetimes_variants.mp h υs (BC.Variants.lookup_mem hlk)

/-- `EnvWrite.visible_current_constructor_refines` for any match target. -/
theorem EnvWrite.visible_current_target_refines
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {τ_p τ_n : BC.Ty}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfind : Ω.findVarPos x = some π.pos)
    (hborrow : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hspine : ∀ root, Ω.lookup π.pos = some root →
      VisibleViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hprepared : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ τ')
    (hacc : BC.Ty.PlaceProj Γ τ Q .immut τ_p Pi) (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hwr : BC.Ty.Write τ Pi τ_n τ')
    (hwrite : EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ α τ') Ω') :
    Refine D Δ Γ Ω Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hal := hwf.allLive_read_hctx hborrow
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨Α, hborrowWf⟩ := hwf.wellFormed_of_envRead_hctx hborrow
  have hhw : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hτ : τ.ValidLifetimes Γ := by
    obtain ⟨root, hlook, -⟩ : ∃ root, Ω.lookup π.pos = some root ∧ True := by
      cases hborrow with
      | base hl _ => exact ⟨_, hl, trivial⟩
    obtain ⟨⟨b, w₀⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
    change w₀ = root at heq
    subst w₀
    have hb := Env.binder_of_findVarPos hfind hget
    subst hb
    have hnh : ∀ a ∈ root.toBC.lifetimes, a ∉ Ω.hidden :=
      hhw.not_mem_named (List.mem_of_getElem? hget)
    have hsub := (hspine root hlook).toBC_lifetimes_subset
    refine hal.2.2.2.mono_on fun a ha hlive => ?_
    refine ((Env.hctx_live_mem_iff Γ Ω a).1 hlive).resolve_right (hnh a (hsub ?_))
    simp [Value.toBC, BC.Ty.lifetimes, ha]
  obtain ⟨hcurrent, hlive⟩ :=
    hacc.write_target_refinement htgt hT hc hwr hτ hborrowWf.2.2.2
  have hwτ' : BC.Ty.WellFormed D Δ.toBC τ' := hprepared.wf_fwd hD hborrowWf.2.2.1
  have hcurrentH : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ' τ :=
    BC.SharedSubtype.hctx_hidden hD
      (fun x hx hm => hhw.not_live x hx (BC.Ty.lifetimes_allLive hlive x hm))
      (fun x hx hm => hhw.not_live x hx (BC.Ty.lifetimes_allLive hτ x hm)) hwτ'.toL
      (BC.Ty.WellFormed.closed _ hwτ') (BC.Ty.WellFormed.closed _ hborrowWf.2.2.2) hcurrent
  have hlft : τ'.lifetimes ⊆ τ.lifetimes := by
    rcases htgt with ⟨αs, τs, rfl, rfl, -⟩ | ⟨τs, W, υs, rfl, hlk, rfl⟩
    · refine hacc.write_lifetimes_subset hwr fun a ha => ?_
      let Γ₀ : BC.LftCtx :=
        { live := (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes,
          frozen := ∅, constraints := ∅,
          frozenLive := fun _ h => absurd h (Finset.notMem_empty _),
          liveValid := fun _ h => absurd h (Finset.notMem_empty _) }
      have hadt : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).ValidLifetimes Γ₀ :=
        BC.Ty.allValidLifetimes_iff_lifetimes.mpr fun _ h => h
      have hcons : (BC.Ty.cons T c τs (T_d.fieldTypes c αs τs)).ValidLifetimes Γ₀ := by
        rw [BC.Ty.ValidLifetimes_cons]
        intro σ hσ
        exact BC.TypeDecl.fieldTypes_allLive
          (fun _ hα => BC.LftValidV_ofOpt.mp ((BC.Ty.ValidLifetimes_adt.mp hadt).1 _
            (List.mem_map_of_mem hα)))
          (BC.Ty.ValidLifetimes_adt.mp hadt).2 c hσ
      exact BC.Ty.allValidLifetimes_iff_lifetimes.mp hcons a ha
    · refine hacc.write_lifetimes_subset hwr fun a ha => ?_
      let Γ₀ : BC.LftCtx :=
        { live := (BC.Ty.variants T τs W).lifetimes,
          frozen := ∅, constraints := ∅,
          frozenLive := fun _ h => absurd h (Finset.notMem_empty _),
          liveValid := fun _ h => absurd h (Finset.notMem_empty _) }
      have hvar : (BC.Ty.variants T τs W).ValidLifetimes Γ₀ :=
        BC.Ty.allValidLifetimes_iff_lifetimes.mpr fun _ h => h
      have hcons : (BC.Ty.cons T c τs υs).ValidLifetimes Γ₀ := by
        rw [BC.Ty.ValidLifetimes_cons]
        exact BC.Ty.ValidLifetimes_variants.mp hvar υs (BC.Variants.lookup_mem hlk)
      exact BC.Ty.allValidLifetimes_iff_lifetimes.mp hcons a ha
  have href := hwrite.visible_currentRefine hwf hhw hinv.closedCycles hfind hborrow hspine
    hprepared hcurrentH hlive hlft (by simpa only [Env.consAnonList_nil] using hinv.varFrozen)
  exact ⟨href, href.preserves hinv⟩

theorem EnvWrite.visible_current_constructor_refines
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfind : Ω.findVarPos x = some π.pos)
    (hborrow : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hspine : ∀ root, Ω.lookup π.pos = some root →
      VisibleViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hprepared : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ τ')
    (hacc : BC.Ty.PlaceProj Γ τ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hex : T_d.ctorExists c = [])
    (hwr : BC.Ty.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) τ')
    (hwrite : EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ α τ') Ω') :
    Refine D Δ Γ Ω Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' := by
  rw [coeLft_eq_map] at hacc
  exact hwrite.visible_current_target_refines hinv hfind hborrow hspine hprepared hacc
    (Or.inl ⟨αs, τs, rfl, rfl, hex⟩) hT hc hwr

/-- Install the original selected current write after supported preparation.
    The cyclic operation supplies checked refinement without extending the
    formal current-view spine or the legacy UpdateView judgement. -/
theorem MatchPreparation.finish_visible_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env} {Ω_c : BC.Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (h : MatchPreparation D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfind : Ω.findVarPos x = some π.pos)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      VisibleViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hacc : BC.Ty.PlaceProj Γ τ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hex : T_d.ctorExists c = [])
    (hwr : BC.Ty.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) τ')
    (hready : ∃ η, EnvRead Ω₁ π (.shrBorrow ℓ α₀ η α τ) ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω₁) η τ')
    (hchosen : ∀ η,
      ∃ selected, EnvWrite Ω π (.shrBorrow ℓ α₀ η α τ') selected ∧ selected.toBC = Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧ Ω_l.toBC = Ω_c := by
  obtain ⟨η, hr₁, hs₁⟩ := h.visible_shared_spine hr hs
  obtain ⟨η', hr', hready⟩ := hready
  cases hr'.det hr₁
  obtain ⟨selected, hwselected, hbc⟩ :=
    hchosen η
  obtain ⟨Ω_l, hwfinal, houtputs⟩ := h.write_visible_image hr hs hwselected
  have hinv₁ := h.refinement.preserves hinv
  have hfind₁ := (h.findVarPos_eq x).trans hfind
  obtain ⟨href, hinv_l⟩ := hwfinal.visible_current_constructor_refines hinv₁ hfind₁ hr₁ hs₁
    hready hacc hT hc hex hwr
  exact ⟨Ω_l, h.refinement.trans href, hinv_l, houtputs.trans hbc⟩

end BorrowCheck.LLBCA

end
