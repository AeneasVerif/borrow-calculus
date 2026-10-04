module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsLocal
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.CurrentViewConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsTransport

@[expose] public section

namespace BorrowCheck.LLBCA

theorem EnvWrite.initialViews_at
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ τ'₀ τ : BC.Value} {α : Option Lifetime}
    (hread : EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hs : ResolvedSharedSubtype D Δ.toBC Γ S τ'₀ τ₀)
    (hw : EnvWrite Ω π (.shrBorrow ℓ P α₀ τ'₀ α τ) Ω') :
    Env.InitialViews D Δ Γ S Ω Ω' := by
  cases hw with
  | @base root out hlook hw hΩ =>
      cases hread with
      | base hlook' hr =>
          have heq := Option.some.inj (hlook'.symm.trans hlook)
          subst_vars
          have hroot : EnvWrite Ω ⟨π.pos, []⟩ out (Ω.update π.pos out) :=
            .base hlook (.base rfl rfl) rfl
          exact hroot.initialViews hlook (InitialViews.of_write hr hs hw)

/-- Rebuild local consistency along any physical initial-view write. Exact BC
    conversion preserves opaque and retained typing contracts; the explicit
    frozen-type guard protects named values. -/
theorem Write.initial_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target : Value} {Pi : PathElems} {Α : BC.LftSet} {allowDead : Bool}
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Value}
    {α : Option Lifetime}
    (hD : D.WellFormed)
    (hread : Read source Pi (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀)
    (hfrozen : BCValueAllFrozenDeep Γ τ₀ → BCValueAllFrozenDeep Γ τ'₀)
    (hw : Write source Pi (.shrBorrow ℓ P α₀ τ'₀ α τ) target)
    (hsrc : source.WellFormed D Δ Γ S Α allowDead) :
    target.WellFormed D Δ Γ S Α allowDead := by
  have hnewwf : τ'₀.WellFormed D Δ.toBC :=
    (hsub.wellFormed_iff hD).mpr (hsrc.read_at hread).2.2.1
  have hsubR := ResolvedSharedSubtype.of_sharedSubtype hD S hsub hnewwf
  generalize heq : Value.shrBorrow ℓ P α₀ τ'₀ α τ = new at hw
  induction hw generalizing Α allowDead with
  | ifThenElse hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsubR hw
      exact ⟨ih hr hsrc.1 rfl, hsrc.2.1, hrel.compatType_exact hsrc.2.2⟩
  | base hPi hout =>
      subst_vars
      have heq := hread.det (.base rfl rfl)
      rw [← heq] at hsrc
      exact ⟨hsrc.1, BC.SharedSubtype.transRule hsubR hsrc.2.1,
        hnewwf, hsrc.2.2.2⟩
  | var hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsubR hw
      obtain ⟨σ, hσ, hchild, ht, hf, hσwf, hforget⟩ := hsrc
      have hf' := hf.write hr hw
        (fun h => ⟨h.1, hfrozen h.2.1, h.2.2⟩)
      exact ⟨σ, hσ, ih hr hchild rfl, hrel.hasType_exact ht, hf', hσwf,
        fun hi => hrel.forgettable (hforget hi)⟩
  | derefBox hv hPi hout hw ih | fakeMutLoan hv hPi hout hw ih =>
      subst_vars
      exact ih (hread.after_child rfl) hsrc rfl
  | derefMutBorrow hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsubR hw
      exact ⟨hsrc.1, hrel.compatType_exact hsrc.2.1,
        ih hr hsrc.2.2.1 rfl, hsrc.2.2.2⟩
  | deadMutBorrow hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsubR hw
      exact ⟨hsrc.1, hsrc.2.1, hrel.hasType_exact hsrc.2.2.1,
        hrel.forgettable hsrc.2.2.2.1,
        ih hr hsrc.2.2.2.2.1 rfl, hsrc.2.2.2.2.2⟩
  | cyclicMutBorrow hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsubR hw
      exact ⟨hsrc.1, hsrc.2.1, hrel.hasType_exact hsrc.2.2.1,
        ih hr hsrc.2.2.2.1 rfl, hsrc.2.2.2.2⟩
  | resLoan hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsubR hw
      obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hrest⟩ := hsrc
      refine ⟨ha, hb, hab, ih hr hc rfl, hrel.compatType_exact hcp, hpf, hs, ?_, hrest⟩
      intro hvis
      obtain ⟨hd, ht, hf⟩ := hh hvis
      exact ⟨hd, hrel.hasType_exact ht, hrel.forgettable hf⟩
  | cyclicResLoan hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsubR hw
      exact ⟨hsrc.1, hsrc.2.1, hsrc.2.2.1,
        ih hr hsrc.2.2.2.1 rfl, hrel.forgettable hsrc.2.2.2.2.1, hsrc.2.2.2.2.2⟩
  | activatedResLoan hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsubR hw
      exact ⟨hsrc.1, hsrc.2.1, ih hr hsrc.2.2.1 rfl,
        hrel.hasType_exact hsrc.2.2.2⟩
  | activatedResBorrow hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsubR hw
      exact ⟨hsrc.1, ih hr hsrc.2.1 rfl, hrel.hasType_exact hsrc.2.2⟩
  | virtualMutLoan hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsubR hw
      exact ⟨ih hr hsrc.1 rfl, hsrc.2.1, hrel.hasType_exact hsrc.2.2.1,
        hsrc.2.2.2.1, hrel.forgettable hsrc.2.2.2.2.1, hsrc.2.2.2.2.2⟩
  | shrLoan hv hPi hout hw ih =>
      subst_vars
      exact ⟨hsrc.1, ih (hread.after_child rfl) hsrc.2 rfl⟩
  | deadShrBorrow hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsubR hw
      exact ⟨hsrc.1, hrel.compatType_exact hsrc.2.1,
        hrel.forgettable hsrc.2.2.1, ih hr hsrc.2.2.2.1 rfl, hsrc.2.2.2.2⟩
  | bot hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsubR hw
      exact ⟨hrel.forgettable hsrc.1, hrel.compatType_exact hsrc.2.1,
        ih hr hsrc.2.2.1 rfl, hsrc.2.2.2⟩
  | @fieldTuple source new target inner inner' vs i Pi Q hv hget hPi hout hw ih =>
      subst_vars
      obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      have hchild := Values.WellFormed.get hsrc i hi
      rw [heq] at hchild
      exact Values.WellFormed.set hsrc hi (ih hr hchild rfl)
  | @fieldAdt source new target inner inner' T n cons αs τs vs i Pi Q
      hv hget hPi hout hw ih =>
      subst_vars
      obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      have hrel := InitialViews.of_write hr hsubR hw
      obtain ⟨⟨T_d, hT, hshape, hαs, hτs, hbound, hfields⟩, hvals, hhead⟩ := hsrc
      have hchild := Values.WellFormed.get hvals i hi
      rw [heq] at hchild
      refine ⟨⟨T_d, hT, hshape, hαs, hτs, hbound, ?_⟩,
        Values.WellFormed.set hvals hi (ih hr hchild rfl), hhead⟩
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
          simpa only [List.getElem_set_self] using hrel.compatType_exact hold
        · simpa [List.getElem_set, Ne.symm hki] using hcomp k hk₀ hk'
      · intro hfalse k hk hk'
        have hk₀ : k < vs.length := by simpa using hk
        by_cases hki : k = i
        · subst k
          have hold := htyped hfalse i hi hk'
          rw [heq] at hold
          simpa only [List.getElem_set_self] using hrel.hasType_exact hold
        · simpa [List.getElem_set, Ne.symm hki] using htyped hfalse k hk₀ hk'

/-- Construct a checked initial step at an arbitrary physical path. The
    replacement's actual shared link is supplied against the source, while all
    enclosing binding guards are derived, including anonymous and outer-frame
    obligations. -/
theorem EnvWrite.initialRefine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ τ'₀ τ : BC.Value} {α : Option Lifetime}
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hborrow : EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀)
    (hlive : ∀ Γ', τ₀.AllValidLifetimes Γ' → τ'₀.AllValidLifetimes Γ')
    (hfrozen : BCValueAllFrozenDeep Γ τ₀ → BCValueAllFrozenDeep Γ τ'₀)
    (hlink : (Value.shrBorrow ℓ P α₀ τ'₀ α τ).SharedBorrowLinked D Δ Γ S Ω)
    (hwrite : EnvWrite Ω π (.shrBorrow ℓ P α₀ τ'₀ α τ) Ω') :
    Refine D Δ Γ S Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hold := Env.wellFormed_read_at hwf.bindingsWf hborrow
  have hwtype := (hsub.wellFormed_iff hwf.declsWf).mpr hold.2.2.1
  have hsubR := ResolvedSharedSubtype.of_sharedSubtype hwf.declsWf S hsub hwtype
  have hcurrent := BC.SharedSubtype.transRule hsubR hold.2.1
  have hnewlive (Γ' : BC.LftCtx)
      (hal : (Value.shrBorrow ℓ P α₀ τ₀ α τ).AllValidLifetimes Γ') :
      (Value.shrBorrow ℓ P α₀ τ'₀ α τ).AllValidLifetimes Γ' :=
    ⟨hal.1, hlive Γ' hal.2.1, hal.2.2⟩
  have hmbnew : (Value.shrBorrow ℓ P α₀ τ'₀ α τ).MutBorrowLinked D Δ Γ Ω := by
    intro Q k β₀ β τ_p c hr
    obtain ⟨hp, heq⟩ := hr.shrBorrow_eq
    cases heq
  cases hwrite with
  | @base root out hlook hw hΩ =>
      subst Ω'
      obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
      simp only at heq
      subst old
      have hmem := List.mem_of_getElem? hget
      have hroot : EnvRead Ω ⟨π.pos, []⟩ root := .base hlook (.base rfl rfl)
      have hr : Read root π.projs (.shrBorrow ℓ P α₀ τ₀ α τ) := by
        cases hborrow with
        | base hlook' hr =>
            have heq := Option.some.inj (hlook'.symm.trans hlook)
            simpa only [heq] using hr
      have hrel := InitialViews.of_write hr hsubR hw
      have hwout := hw.initial_wellFormed hwf.declsWf hr hsub hfrozen
        (hwf.bindingsWf _ hmem)
      have halout := (hwf.allLive_of_envRead hroot).write hw
        (hnewlive Γ (hwf.allLive_of_envRead hborrow))
      have hmbout : out.MutBorrowLinked D Δ Γ Ω :=
        hw.mutBorrowLinked (hwf.mutBorrowLinked_of_envRead hroot) hmbnew
      have hsbout : out.SharedBorrowLinked D Δ Γ S Ω :=
        hw.sharedBorrowLinked (hwf.sharedBorrowLinked_of_envRead hroot) hlink
      refine .step (.initial hlook hr hsubR hcurrent hw ?_
        (.base hlook (.base rfl rfl) rfl)) (.refl rfl)
      refine ⟨b, root, hget, hwout, halout, hmbout, hsbout, ?_, ?_⟩
      · intro hAnon
        exact hrel.forgettable (hinv.core.anonDroppable hmem hAnon)
      · intro houter
        have houtget : Ω.outFrames.bindings[π.pos - Ω.curFrame.bindings.length]? =
            some (b, root) := by
          rw [Env.outFrames_bindings]
          rwa [Env.bindings_eq_curFrame_append, List.getElem?_append_right houter] at hget
        have hf := hinv.core.outerFrozen _ (List.mem_of_getElem? houtget)
        exact hf.write hw (hnewlive _ (hf.read hr))

end BorrowCheck.LLBCA

end
