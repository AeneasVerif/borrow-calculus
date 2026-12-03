module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.VisibleSpinePreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsInvariant
public import BorrowCheck.BC.Proofs.Basic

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
        CyclicReprList.set hget (ih (hr.after_child (by simpa [Value.childAt] using hget)) h)⟩
  | fieldVariants hv hget hp hout hw ih =>
      subst_vars
      exact ⟨rfl, rfl, rfl, ⟨∅, .refl⟩,
        CyclicReprList.set hget (ih (hr.after_child (by simpa [Value.childAt] using hget)) h)⟩

theorem VisibleViewSpine.write_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target : Value} {Pi : PathElems} {Α : BC.LftSet}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    (hD : D.WellFormed)
    (hs : VisibleViewSpine Γ source Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hc : BC.SharedSubtype D Δ.toBC Γ τ' τ)
    (hnew : (Value.shrBorrow ℓ α₀ τ₀ α τ').WellFormed D Δ Γ ∅)
    (hw : Write source Pi (.shrBorrow ℓ α₀ τ₀ α τ') target)
    (hsrc : source.WellFormed D Δ Γ Α) : target.WellFormed D Δ Γ Α := by
  have hleaf : CyclicRepr D Δ Γ (.shrBorrow ℓ α₀ τ₀ α τ)
      (.shrBorrow ℓ α₀ τ₀ α τ') := ⟨rfl, rfl, rfl, rfl, hc⟩
  generalize heq : Value.shrBorrow ℓ α₀ τ₀ α τ' = new at hw
  induction hw generalizing Α with
  | ifThenElse hv hp hout hw ih => subst_vars; cases hs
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
  | @fieldAdt source new target inner inner' T n cons αs τs vs i Pi Q hv hget hp hout hw ih =>
      subst_vars
      cases cons with
      | false => cases hs
      | true =>
          obtain ⟨hi, hs⟩ := hs
          have he := (List.getElem?_eq_some_iff.mp hget).2
          have hfield := Values.WellFormed.get hsrc.2.1 i hi
          rw [he] at hs hfield
          have hchild := ih hs hfield rfl
          have hrel := CyclicRepr.of_write hs.read hleaf hw
          obtain ⟨⟨T_d, hT, hshape, hαs, hτs, hbound, hfields⟩, hvals, hhead⟩ := hsrc
          refine ⟨⟨T_d, hT, hshape, hαs, hτs, hbound, ?_⟩,
            Values.WellFormed.set hvals hi hchild, hhead⟩
          dsimp only
          intro τf hf
          obtain ⟨hlen, hcomp, htyped⟩ := hfields τf hf
          refine ⟨by simpa using hlen, ?_, ?_⟩
          · intro k hk hk'
            have hk₀ : k < vs.length := by simpa using hk
            by_cases hki : k = i
            · subst k
              have hold := hcomp i hi hk'
              rw [he] at hold
              have hout := hrel.compatType hD hfield hchild hold
              simpa only [List.getElem_set_self] using hout
            · simpa [List.getElem_set, Ne.symm hki] using hcomp k hk₀ hk'
          · intro hfalse
            cases hfalse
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target : Value} {Pi : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    (hs : VisibleViewSpine Γ source Pi (.shrBorrow ℓ α₀ τ₀ α τ))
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

theorem EnvWrite.visible_currentRefine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hclosed : Ω.ClosedCycles)
    (hfind : Ω.findVarPos x = some π.pos)
    (hborrow : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hspine : ∀ root, Ω.lookup π.pos = some root →
      VisibleViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hinitial : BC.SharedSubtype D Δ.toBC Γ τ₀ τ')
    (hcurrent : BC.SharedSubtype D Δ.toBC Γ τ' τ)
    (hlive : τ'.ValidLifetimes Γ)
    (hwrite : EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ α τ') Ω') :
    Refine D Δ Γ Ω Ω' := by
  have hwold := Env.wellFormed_read_at hwf.bindingsWf hborrow hwf.declsWf
  have hwtype' : BC.Ty.WellFormed D Δ.toBC τ' := hinitial.wf_fwd hwf.declsWf hwold.2.2.1
  have hwtype := hwtype'.toL
  have hwnew : (Value.shrBorrow ℓ α₀ τ₀ α τ').WellFormed D Δ Γ ∅ :=
    ⟨hwold.1, hinitial, hwold.2.2.1, hwtype'⟩
  have halold := hwf.allLive_of_envRead hborrow
  have halnew : (Value.shrBorrow ℓ α₀ τ₀ α τ').AllValidLifetimes Γ :=
    ⟨halold.1, halold.2.1, halold.2.2.1, hlive⟩
  have hmbnew : (Value.shrBorrow ℓ α₀ τ₀ α τ').MutBorrowLinked D Δ Γ Ω := by
    intro Q k β₀ β τ_p_0 τ_p c hr
    obtain ⟨hp, heq⟩ := hr.shrBorrow_eq
    cases heq
  have hsbnew : (Value.shrBorrow ℓ α₀ τ₀ α τ').SharedBorrowLinked D Δ Γ Ω := by
    intro Q k β₀ σ₀ β σ hr
    obtain ⟨hp, heq⟩ := hr.shrBorrow_eq
    cases heq
    exact hwf.sbToSl hborrow
  have hleaf : CyclicRepr D Δ Γ (.shrBorrow ℓ α₀ τ₀ α τ)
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
      have halout := (hwf.allLive_of_envRead hroot).write hw halnew
      have hmbout : out.MutBorrowLinked D Δ Γ Ω :=
        hw.mutBorrowLinked (hwf.mutBorrowLinked_of_envRead hroot) hmbnew
      have hsbout : out.SharedBorrowLinked D Δ Γ Ω :=
        hw.sharedBorrowLinked (hwf.sharedBorrowLinked_of_envRead hroot) hsbnew
      have hpairs := hs.write_cyclicPairs hrel hw
        (hwf.toWellFormed.cyclicPairs_of_closed hclosed hlook)
      refine .step (.cyclic hlook hrel ?_ hpairs
        (.base hlook (.base rfl rfl) rfl)) (.refl rfl)
      refine ⟨b, root, hget, hwout, halout, hmbout, hsbout, ?_, ?_⟩
      · intro hAnon
        have hn := Env.binder_of_findVarPos hfind hget
        rw [hn] at hAnon
        cases hAnon
      · intro houter
        exact (Nat.not_le_of_gt (Env.lt_curFrame_length_of_findVarPos hfind) houter).elim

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
  rcases htgt with ⟨αs, τs, rfl, rfl⟩ | ⟨τs, W, υs, rfl, hlk, rfl⟩
  · obtain ⟨Td, hd, hlenα, hlenτ⟩ := (BC.Ty.WellFormedL.adt_iff.mp hleaf.toL).1
    obtain rfl := hT.unique hd
    exact ha.write_constructor_refinement hT hc (by simpa using hlenα.symm) hlenτ hw hl hwf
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
    (hprepared : BC.SharedSubtype D Δ.toBC Γ τ₀ τ')
    (hacc : BC.Ty.PlaceProj Γ τ Q .immut τ_p Pi) (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hwr : BC.Ty.Write τ Pi τ_n τ')
    (hwrite : EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ α τ') Ω') :
    Refine D Δ Γ Ω Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hal := hwf.allLive_of_envRead hborrow
  obtain ⟨Α, hborrowWf⟩ := hwf.wellFormed_of_envRead hborrow
  obtain ⟨hcurrent, hlive⟩ :=
    hacc.write_target_refinement htgt hT hc hwr hal.2.2.2 hborrowWf.2.2.2
  have href := hwrite.visible_currentRefine hwf hinv.closedCycles hfind hborrow hspine
    hprepared hcurrent hlive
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
    (hprepared : BC.SharedSubtype D Δ.toBC Γ τ₀ τ')
    (hacc : BC.Ty.PlaceProj Γ τ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hwr : BC.Ty.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) τ')
    (hwrite : EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ α τ') Ω') :
    Refine D Δ Γ Ω Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' := by
  rw [coeLft_eq_map] at hacc
  exact hwrite.visible_current_target_refines hinv hfind hborrow hspine hprepared hacc
    (Or.inl ⟨αs, τs, rfl, rfl⟩) hT hc hwr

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
    (hwr : BC.Ty.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) τ')
    (hready : ∃ η, EnvRead Ω₁ π (.shrBorrow ℓ α₀ η α τ) ∧
      BC.SharedSubtype D Δ.toBC Γ η τ')
    (hchosen : ∀ η, BC.SharedSubtype D Δ.toBC Γ η τ₀ →
      BC.SharedSubtype D Δ.toBC Γ η τ' →
      ∃ selected, EnvWrite Ω π (.shrBorrow ℓ α₀ η α τ') selected ∧ selected.toBC = Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧ Ω_l.toBC = Ω_c := by
  obtain ⟨η, hr₁, hs₁, hbelow⟩ := h.visible_shared_spine hr hs
  obtain ⟨η', hr', hready⟩ := hready
  cases hr'.det hr₁
  obtain ⟨selected, hwselected, hbc⟩ := hchosen η hbelow hready
  obtain ⟨Ω_l, hwfinal, houtputs⟩ := h.write_visible_image hr hs hwselected
  have hinv₁ := h.refinement.preserves hinv
  have hfind₁ := (h.findVarPos_eq x).trans hfind
  obtain ⟨href, hinv_l⟩ := hwfinal.visible_current_constructor_refines hinv₁ hfind₁ hr₁ hs₁
    hready hacc hT hc hwr
  exact ⟨Ω_l, h.refinement.trans href, hinv_l, houtputs.trans hbc⟩

end BorrowCheck.LLBCA

end
