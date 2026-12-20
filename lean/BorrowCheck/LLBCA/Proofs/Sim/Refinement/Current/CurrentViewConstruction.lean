module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Refinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorView
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Env.update_overwrite (Ω : Env) (i : Nat) (v w : Value) :
    (Ω.update i v).update i w = Ω.update i w := by
  have h : ∀ es i, Env.updateElems (Env.updateElems es i v) i w =
      Env.updateElems es i w := by
    intro es
    induction es with
    | nil => intro i; rfl
    | cons e es ih =>
        intro i
        cases e with
        | frame => exact congrArg (EnvElem.frame :: ·) (ih i)
        | binding b old =>
            cases i with
            | zero => rfl
            | succ i => exact congrArg (EnvElem.binding b old :: ·) (ih i)
  exact congrArg (fun es => Env.mk es Ω.upConstraints) (h Ω.elems i)

/-- Changing the current type along the canonical spine preserves local WF
    when the replacement borrow is locally WF. Compatibility transports the
    enclosing mutable promise and constructor-field layout constraints. The spine context
    `Γ_s` is independent of the well-formedness context. -/
theorem CurrentViewSpine.write_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s Γ : BC.LftCtx}
    {source target : Value} {Pi : PathElems} {Α : BC.LftSet}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ τ' : BC.Ty}
    {α : Option Lifetime}
    (hD : D.WellFormed)
    (hspine : CurrentViewSpine Γ_s source Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hc : BC.Compat D τ' τ)
    (hnew : (Value.shrBorrow ℓ α₀ τ₀ α τ').WellFormed D Δ Γ ∅)
    (hw : Write source Pi (.shrBorrow ℓ α₀ τ₀ α τ') target)
    (hsrc : source.WellFormed D Δ Γ Α) :
    target.WellFormed D Δ Γ Α := by
  generalize heq : Value.shrBorrow ℓ α₀ τ₀ α τ' = new at hw
  induction hw generalizing Α with
  | base hPi hout =>
      subst_vars
      exact hnew
  | derefBox hv hPi hout hw ih =>
      subst_vars
      exact ih hspine hsrc rfl
  | @derefMutBorrow source new target k β₀ β σ₀ σ inner inner' Pi Q hv hPi hout hw ih =>
      subst_vars
      change CurrentViewSpine Γ_s inner Q _ at hspine
      have hchild := ih hspine hsrc.2.2.2.1 rfl
      have hrel := CurrentViews.of_write hspine hc hw
      exact ⟨hsrc.1, hrel.compatType hD hsrc.2.2.2.1 hchild hsrc.2.1, hsrc.2.2.1, hchild,
        hsrc.2.2.2.2⟩
  | shrLoan hv hPi hout hw ih =>
      subst_vars
      exact ⟨hsrc.1, ih hspine hsrc.2 rfl⟩
  | fakeMutLoan hv hPi hout hw ih =>
      subst_vars
      exact ih hspine.2 hsrc rfl
  | @fieldTuple source new target inner inner' vs i Pi Q hv hget hPi hout hw ih =>
      subst_vars
      obtain ⟨hi, hs⟩ := hspine
      have heq : vs[i] = inner :=
        Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hget)
      have hfield := Values.WellFormed.get hsrc i hi
      rw [heq] at hs hfield
      exact Values.WellFormed.set hsrc hi (ih hs hfield rfl)
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i Pi Q
      hv hget hPi hout hw ih =>
      subst_vars
      cases cons with
      | false => cases hspine
      | true =>
          obtain ⟨hi, hs⟩ := hspine
          have heq : vs[i] = inner :=
            Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hget)
          simp only [Value.WellFormed] at hsrc ⊢
          obtain ⟨T_d, hT, hshape, hαs, hτs, hbound, hcons, hnc, hlen, hcomp, htyped, hvals,
            hhead⟩ := hsrc
          have hfield := Values.WellFormed.get hvals i hi
          rw [heq] at hs hfield
          have hchild := ih hs hfield rfl
          have hrel := CurrentViews.of_write hs hc hw
          refine ⟨T_d, hT, hshape, hαs, hτs, hbound, hcons, hnc, by simpa using hlen, ?_,
            nofun, Values.WellFormed.set hvals hi hchild, hhead⟩
          intro k hk hk'
          have hk₀ : k < vs.length := by simpa using hk
          by_cases hki : k = i
          · subst k
            have hold := hcomp i hi hk'
            rw [heq] at hold
            have hout := hrel.compatType hD hfield hchild hold
            simpa only [List.getElem_set_self] using hout
          · simpa [List.getElem_set, Ne.symm hki] using hcomp k hk₀ hk'
  | var hv hPi hout hw ih
  | resLoan hv hPi hout hw ih | activatedResLoan hv hPi hout hw ih
  | activatedResBorrow hv hPi hout hw ih | cyclicResLoan hv hPi hout hw ih
  | cyclicMutBorrow hv hPi hout hw ih | pinnedMutBorrow hv hPi hout hw ih
  | virtualMutLoan hv hPi hout hw ih | bot hv hPi hout hw ih
  | deadMutBorrow hv hPi hout hw ih | deadShrBorrow hv hPi hout hw ih
  | ifThenElse hv hPi hout hw ih | fieldVariants hv hget hPi hout hw ih =>
      subst_vars
      cases hspine

theorem Read.shrBorrow_eq {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ : BC.Ty} {α : Option Lifetime} {Pi : PathElems} {v : Value}
    (h : Read (.shrBorrow ℓ α₀ τ₀ α τ) Pi v) :
    Pi = [] ∧ v = .shrBorrow ℓ α₀ τ₀ α τ := by
  cases Pi with
  | nil => exact ⟨rfl, h.det (.base rfl rfl)⟩
  | cons e Pi =>
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => cases hc

/-- The current-view spine only crosses BC-visible positions, so the BC view of its endpoint
    contributes no lifetime beyond those of the BC view of its root. -/
theorem CurrentViewSpine.toBC_lifetimes_subset {Γ : BC.LftCtx} {w : Value} :
    ∀ {Pi : PathElems} {v : Value}, CurrentViewSpine Γ v Pi w →
      w.toBC.lifetimes ⊆ v.toBC.lifetimes := by
  intro Pi
  induction Pi with
  | nil =>
      intro v h
      simp only [CurrentViewSpine] at h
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

/-- Once preparation has made the existing initial view support the desired
    current view, the actual current write is a checked refinement. The new
    binding's guards are constructed from source linkage and the strict spine. The
    initial view supports the new current view in `Γ ∪ {hidden(Ω), ∅}`, where the binding is
    well formed (the pinned initial view may mention hidden lifetimes). -/
theorem EnvWrite.currentRefine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hfind : Ω.findVarPos x = some π.pos)
    (hborrow : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hspine : ∀ root, Ω.lookup π.pos = some root →
      CurrentViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hnonempty : α ≠ none)
    (hinitial : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ τ')
    (hcurrent : BC.SharedSubtype D Δ.toBC Γ τ' τ)
    (hlive : τ'.ValidLifetimes Γ)
    (hlft : τ'.lifetimes ⊆ τ.lifetimes)
    (hwrite : EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ α τ') Ω')
    (hvf : Env.VarPayloadsFrozen Γ Ω) :
    Refine D Δ Γ Ω Ω' := by
  have hwold := Env.wellFormed_read_at hwf.bindingsWf hborrow hwf.declsWf
  have hwtype' : BC.Ty.WellFormed D Δ.toBC τ' := hinitial.wf_fwd hwf.declsWf hwold.2.2.1
  have hwtype := hwtype'.toL
  have hc := hcurrent.toCompatRec hwf.declsWf hwtype hwtype'.closed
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
  cases hwrite with
  | @base root out hlook hw hΩ =>
      subst Ω'
      obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
      simp only at heq
      subst old
      have hmem := List.mem_of_getElem? hget
      have hroot : EnvRead Ω ⟨π.pos, []⟩ root := .base hlook (.base rfl rfl)
      have hs := hspine root hlook
      have hwout := hs.write_wellFormed hwf.declsWf hc hwnew hw (hwf.bindingsWf _ hmem)
      have halout := (hwf.allLive_read_hctx hroot).write hw halnew
      have hmbout : out.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
        hw.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hroot) hmbnew
      have hsbout : out.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
        hw.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hroot) hsbnew
      have hrd : Read root π.projs (.shrBorrow ℓ α₀ τ₀ α τ) := by
        cases hborrow with
        | base hl hr =>
            obtain rfl := Option.some.inj (hl.symm.trans hlook)
            exact hr
      refine .step (.current hlook hs hnonempty hinitial hcurrent hw ?_
        (.base hlook (.base rfl rfl) rfl)) (.refl rfl)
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
        rw [Write.varPayloads_eq_of_no_var hrd hw hs.var_not_mem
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

/-- Complete the selected shared constructor write once its existing initial
    view has been prepared. The exact BC access/write supplies the current
    bound and lifetime validity; all output invariant obligations are proved. -/
theorem EnvWrite.current_constructor_refines
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfind : Ω.findVarPos x = some π.pos)
    (hborrow : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hspine : ∀ root, Ω.lookup π.pos = some root →
      CurrentViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hnonempty : α ≠ none)
    (hprepared : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ τ')
    (hacc : BC.Ty.PlaceProj Γ τ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hex : T_d.ctorExists c = [])
    (hwr : BC.Ty.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) τ')
    (hwrite : EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ α τ') Ω') :
    Refine D Δ Γ Ω Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hal := hwf.allLive_of_envRead hborrow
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
    refine ((BC.LftCtx.extend_nil_live Γ Ω.hidden a).1 hlive).resolve_right (hnh a (hsub ?_))
    simp [Value.toBC, BC.Ty.lifetimes, ha]
  rw [coeLft_eq_map] at hacc
  have hleaf := hacc.wellFormed hborrowWf.2.2.2.toL
  obtain ⟨Td, hd, hlenα, hlenτ⟩ := (BC.Ty.WellFormedL.adt_iff.mp hleaf).1
  obtain rfl := hT.unique hd
  obtain ⟨hcurrent, hlive⟩ :=
    hacc.write_constructor_refinement hT hc
      (by simpa only [List.length_map] using hlenα.symm) hlenτ hex hwr hτ hborrowWf.2.2.2
  have hlft : τ'.lifetimes ⊆ τ.lifetimes := by
    refine hacc.write_lifetimes_subset hwr fun a ha => ?_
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
  have href := hwrite.currentRefine hwf hhw hfind hborrow hspine hnonempty
    hprepared hcurrent hlive hlft (by simpa only [Env.consAnonList_nil] using hinv.varFrozen)
  exact ⟨href, href.preserves hinv⟩

end BorrowCheck.LLBCA

end
