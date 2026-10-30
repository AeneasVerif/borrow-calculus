module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Refinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorView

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
  exact congrArg Env.mk (h Ω.elems i)

/-- Changing the current type along the canonical spine preserves local WF
    when the replacement borrow is locally WF. Compatibility transports the
    enclosing mutable promise and constructor-field layout constraints. -/
theorem CurrentViewSpine.write_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source target : Value} {Pi : PathElems} {Α : BC.LftSet}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ τ' : BC.Value}
    {α : Option Lifetime}
    (hD : D.WellFormed)
    (hspine : CurrentViewSpine Γ source Pi (.shrBorrow ℓ α₀ τ₀ α τ))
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
      change CurrentViewSpine Γ inner Q _ at hspine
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
  | @fieldAdt source new target inner inner' T n cons αs τs vs ηs i Pi Q
      hv hget hPi hout hw ih =>
      subst_vars
      cases cons with
      | false => cases hspine
      | true =>
          obtain ⟨hi, hs⟩ := hspine
          have heq : vs[i] = inner :=
            Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hget)
          have hfield := Values.WellFormed.get hsrc.2.1 i hi
          rw [heq] at hs hfield
          have hchild := ih hs hfield rfl
          have hrel := CurrentViews.of_write hs hc hw
          obtain ⟨⟨T_d, hT, hshape, hαs, hτs, hbound, hηs, hfields⟩, hvals, hhead⟩ := hsrc
          refine ⟨⟨T_d, hT, hshape, hαs, hτs, hbound, hηs, ?_⟩,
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
              rw [heq] at hold
              have hout := hrel.compatType hD hfield hchild hold
              simpa only [List.getElem_set_self] using hout
            · simpa [List.getElem_set, Ne.symm hki] using hcomp k hk₀ hk'
          · intro hfalse
            cases hfalse
  | var hv hPi hout hw ih
  | resLoan hv hPi hout hw ih | activatedResLoan hv hPi hout hw ih
  | activatedResBorrow hv hPi hout hw ih | cyclicResLoan hv hPi hout hw ih
  | cyclicMutBorrow hv hPi hout hw ih
  | virtualMutLoan hv hPi hout hw ih | bot hv hPi hout hw ih
  | ifThenElse hv hPi hout hw ih | ghost hv hPi hout hw ih =>
      subst_vars
      cases hspine

theorem Read.shrBorrow_eq {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ : BC.Value} {α : Option Lifetime} {Pi : PathElems} {v : Value}
    (h : Read (.shrBorrow ℓ α₀ τ₀ α τ) Pi v) :
    Pi = [] ∧ v = .shrBorrow ℓ α₀ τ₀ α τ := by
  cases Pi with
  | nil => exact ⟨rfl, h.det (.base rfl rfl)⟩
  | cons e Pi =>
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => cases hc

/-- A BC write adds no lifetime but those of the written type (outside the layout
    annotations). -/
theorem BC.Write.lifetimes_subset {τ n τ' : BC.Value} {Pi : BC.PathElems}
    (h : BC.Write τ Pi n τ') : τ'.lifetimes ⊆ τ.lifetimes ∪ n.lifetimes := by
  induction h with
  | base _ hout => subst hout; exact Finset.subset_union_right
  | derefBox hv _ hout _ ih =>
      subst hv hout
      simpa only [BC.Value.lifetimes] using ih
  | derefMutBorrow hv _ hout _ ih =>
      subst hv hout
      simp only [BC.Value.lifetimes]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inl (Or.inr hx))
      · rcases Finset.mem_union.mp (ih hx) with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | mutLoan hv _ hout _ ih | derefShrBorrow hv _ hout _ ih | shrLoan hv _ hout _ ih =>
      subst hv hout
      simp only [BC.Value.lifetimes]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · rcases Finset.mem_union.mp (ih hx) with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | resLoan hv _ hout _ ih =>
      subst hv hout
      simp only [BC.Value.lifetimes]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
      · rcases Finset.mem_union.mp (ih hx) with h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inr hx))
      · exact Or.inl (Or.inr hx)
  | fieldTuple hv hget _ hout _ ih =>
      subst hv hout
      simp only [BC.Value.lifetimes]
      intro x hx
      rcases (BC.Values.mem_foldl_lifetimes_iff.mp hx).resolve_left (Finset.notMem_empty x)
        with ⟨υ, hυ, hxυ⟩
      rcases List.mem_or_eq_of_mem_set hυ with hυ | rfl
      · exact Finset.mem_union_left _ (BC.Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨υ, hυ, hxυ⟩))
      · rcases Finset.mem_union.mp (ih hxυ) with h | h
        · exact Finset.mem_union_left _ (BC.Values.mem_foldl_lifetimes_iff.mpr
            (Or.inr ⟨_, List.mem_of_getElem? hget, h⟩))
        · exact Finset.mem_union_right _ h
  | fieldCons hv hget _ hout _ ih =>
      subst hv hout
      simp only [BC.Value.lifetimes]
      intro x hx
      rcases (BC.Values.mem_foldl_lifetimes_iff.mp hx).resolve_left (Finset.notMem_empty x)
        with ⟨υ, hυ, hxυ⟩
      rcases List.mem_or_eq_of_mem_set hυ with hυ | rfl
      · exact Finset.mem_union_left _ (BC.Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨υ, hυ, hxυ⟩))
      · rcases Finset.mem_union.mp (ih hxυ) with h | h
        · exact Finset.mem_union_left _ (BC.Values.mem_foldl_lifetimes_iff.mpr
            (Or.inr ⟨_, List.mem_of_getElem? hget, h⟩))
        · exact Finset.mem_union_right _ h

/-- The constructor view written over an ADT type reached by a BC access mentions only
    lifetimes of the accessed type (outside the layout annotations). -/
theorem BC.Write.constructor_lifetimes_subset {Γ : BC.LftCtx} {τ τ' : BC.Value}
    {Q : List BC.Proj} {k : BC.Capa} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl}
    {c : Nat} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hacc : BC.Access Γ τ Q k (.adt T (αs.map BC.LftVar.ofOpt) τs) Pi)
    (hwr : BC.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs [])) τ') :
    τ'.lifetimes ⊆ τ.lifetimes := by
  intro x hx
  rcases Finset.mem_union.mp (BC.Write.lifetimes_subset hwr hx) with h | h
  · exact h
  · apply BC.Access.lifetimes_subset hacc
    simp only [BC.Value.lifetimes] at h
    rcases (BC.Values.mem_foldl_lifetimes_iff.mp h).resolve_left (Finset.notMem_empty x)
      with ⟨υ, hυ, hxυ⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hυ
    rcases BC.TypeDecl.mem_lifetimes_fieldTypes hj hxυ with ha | hg | ⟨v, hv, hxv⟩
    · simp only [BC.Value.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
        List.mem_map]
      refine Or.inl ⟨_, ⟨some x, ha, rfl⟩, ?_⟩
      simp [BC.LftVar.ofOpt, BC.LftVar.toFree?]
    · simp at hg
    · simp only [BC.Value.lifetimes]
      exact Finset.mem_union_right _
        (BC.Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨v, hv, hxv⟩))

/-- Once preparation has made the existing initial view support the desired
    current view, the actual current write is a checked refinement. The new
    binding's guards are constructed from source linkage and the strict spine. -/
theorem EnvWrite.currentRefine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Value} {α : Option Lifetime}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hfind : Ω.findVarPos x = some π.pos)
    (hborrow : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hspine : ∀ root, Ω.lookup π.pos = some root →
      CurrentViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hnonempty : α ≠ none)
    (hinitial : BC.SharedSubtype D Δ.toBC Γ τ₀ τ')
    (hcurrent : BC.SharedSubtype D Δ.toBC Γ τ' τ)
    (hlive : τ'.AllValidLifetimes Γ)
    (hwrite : EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ α τ') Ω') (hhw : HiddenWf D Γ Ω)
    (hτ' : τ'.lifetimes ⊆ τ.lifetimes) :
    Refine D Δ Γ Ω Ω' := by
  have hwold := Env.wellFormed_read_at hwf.bindingsWf hborrow hwf.declsWf
  have hwtype' : BC.Value.WellFormed D Δ.toBC τ' := hinitial.wf_fwd hwf.declsWf hwold.2.2.1
  have hwtype := hwtype'.toL
  have hc := hcurrent.toCompatRec hwf.declsWf hwtype hwtype'.closed
  have hwnew : (Value.shrBorrow ℓ α₀ τ₀ α τ').WellFormed D Δ Γ ∅ :=
    ⟨.shrBorrow rfl rfl hwold.2.1
        ⟨BC.ExtLftCtx.notForbidden_ext Γ _, BC.ExtLftCtx.notForbidden_ext Γ _⟩
        (by
          rw [BC.ExtLftCtx.seal_ext]
          exact BC.SharedSubtype.toExt (BC.ExtSubtypeMode.isShared_sharedExists α) hinitial),
      hwold.2.1, hwold.2.2.1, hwtype'⟩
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
      have halout := (hwf.allLive_of_envRead hroot).write hw halnew
      have hmbout : out.MutBorrowLinked D Δ Γ Ω :=
        hw.mutBorrowLinked (hwf.mutBorrowLinked_of_envRead hroot) hmbnew
      have hsbout : out.SharedBorrowLinked D Δ Γ Ω :=
        hw.sharedBorrowLinked (hwf.sharedBorrowLinked_of_envRead hroot) hsbnew
      refine .step (.current hlook hs hnonempty hinitial hcurrent hw ?_
        (.base hlook (.base rfl rfl) rfl)) (.refl rfl)
      have hr : Read root π.projs (.shrBorrow ℓ α₀ τ₀ α τ) := by
        cases hborrow with
        | base hlook' hr =>
            have heq := Option.some.inj (hlook'.symm.trans hlook)
            simpa only [heq] using hr
      refine ⟨b, root, hget, hwout, halout, hmbout, hsbout, ?_, ?_, ?_, ?_⟩
      · intro hAnon
        have hn := Env.binder_of_findVarPos hfind hget
        rw [hn] at hAnon
        cases hAnon
      · intro houter
        exact (Nat.not_le_of_gt (Env.lt_curFrame_length_of_findVarPos hfind) houter).elim
      · intro x hx
        have himg : (Value.shrBorrow ℓ α₀ τ₀ α τ').toBC.lifetimes ⊆
            (Value.shrBorrow ℓ α₀ τ₀ α τ).toBC.lifetimes ∪ ∅ := by
          rw [Finset.union_empty]
          simp only [Value.toBC, BC.Value.lifetimes]
          exact Finset.union_subset_union (subset_refl _) hτ'
        have h := hw.toBC_lifetimes_subset_union hr himg
        rw [Finset.union_empty] at h
        have hroot := hhw.named x root (hx ▸ hmem)
        exact Finset.eq_empty_iff_forall_notMem.mpr fun z hz => by
          have hz' : z ∈ root.toBC.lifetimes ∩ Γ.hidden :=
            Finset.mem_inter.mpr ⟨h (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩
          rw [hroot] at hz'
          exact Finset.notMem_empty z hz'
      · intro a ha
        rw [Multiset.mem_toFinset, hw.retained_congr hr (by simp only [Value.retained])] at ha
        exact hhw.hiddenOf_hidden_of_mem hmem a (Multiset.mem_add.mpr (Or.inr ha))

/-- Complete the selected shared constructor write once its existing initial
    view has been prepared. The exact BC access/write supplies the current
    bound and lifetime validity; all output invariant obligations are proved. -/
theorem EnvWrite.current_constructor_refines
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Value} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfind : Ω.findVarPos x = some π.pos)
    (hborrow : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hspine : ∀ root, Ω.lookup π.pos = some root →
      CurrentViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hnonempty : α ≠ none)
    (hprepared : BC.SharedSubtype D Δ.toBC Γ τ₀ τ')
    (hacc : BC.Access Γ τ Q .immut (.adt T αs τs) Pi)
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hex : T_d.ctorExists c = [])
    (hwr : BC.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs [])) τ')
    (hwrite : EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ α τ') Ω') :
    Refine D Δ Γ Ω Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hal := hwf.allLive_of_envRead hborrow
  obtain ⟨Α, hborrowWf⟩ := hwf.wellFormed_of_envRead hborrow
  rw [coeLft_eq_map] at hacc
  have hleaf := hacc.wellFormed hborrowWf.2.2.2.toL
  obtain ⟨Td, hd, hlenα, hlenτ⟩ := (BC.Value.WellFormedL.adt_iff.mp hleaf).1
  obtain rfl := hT.unique hd
  obtain ⟨hcurrent, hlive⟩ :=
    hacc.write_constructor_refinement hD hT hc
      (by simpa only [List.length_map] using hlenα.symm) hex hwr hal.2.2.2 hborrowWf.2.2.2
  have href := hwrite.currentRefine hwf hfind hborrow hspine hnonempty
    hprepared hcurrent hlive (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf)
    (BC.Write.constructor_lifetimes_subset hacc hwr)
  exact ⟨href, href.preserves hinv⟩

end BorrowCheck.LLBCA

end
