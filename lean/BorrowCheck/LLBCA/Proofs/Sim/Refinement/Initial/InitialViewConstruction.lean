module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsLocal
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.CurrentViewConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsTransport
public import BorrowCheck.LLBCA.Proofs.WfCtxP2

@[expose] public section

namespace BorrowCheck.LLBCA

theorem EnvWrite.initialViews_at
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ'₀ τ : BC.Ty} {α : Option Lifetime}
    (hread : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hs : BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀)
    (hw : EnvWrite Ω π (.shrBorrow ℓ α₀ τ'₀ α τ) Ω') :
    Env.InitialViews D Δ Γ Ω Ω' := by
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
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Ty}
    {α : Option Lifetime}
    (hread : Read source Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀)
    (hnewwf : BC.Ty.WellFormed D Δ.toBC τ'₀)
    (hfrozen : BCValueAllFrozenDeep Γ τ₀ → BCValueAllFrozenDeep Γ τ'₀)
    (hw : Write source Pi (.shrBorrow ℓ α₀ τ'₀ α τ) target)
    (hsrc : source.WellFormed D Δ Γ Α allowDead) :
    target.WellFormed D Δ Γ Α allowDead := by
  generalize heq : Value.shrBorrow ℓ α₀ τ'₀ α τ = new at hw
  induction hw generalizing Α allowDead with
  | ifThenElse hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsub hw
      exact ⟨ih hr hsrc.1 rfl, hsrc.2.1, hrel.compatType_exact hsrc.2.2.1, hsrc.2.2.2⟩
  | base hPi hout =>
      subst_vars
      have heq := hread.det (.base rfl rfl)
      rw [← heq] at hsrc
      exact ⟨hsrc.1, BC.SubtypeM.trans hsub hsrc.2.1,
        hnewwf, hsrc.2.2.2⟩
  | var hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsub hw
      obtain ⟨σ, hσ, hchild, ht, hf, hσwf, hforget, hcopy⟩ := hsrc
      have hf' := hf.write hr hw
        (fun h => ⟨h.1, hfrozen h.2.1, h.2.2⟩)
      exact ⟨σ, hσ, ih hr hchild rfl, hrel.hasType_exact ht, hf', hσwf,
        fun hi => hrel.forgettable (hforget hi), hcopy⟩
  | derefBox hv hPi hout hw ih | fakeMutLoan hv hPi hout hw ih =>
      subst_vars
      exact ih (hread.after_child rfl) hsrc rfl
  | derefMutBorrow hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsub hw
      exact ⟨hsrc.1, hrel.compatType_exact hsrc.2.1, hsrc.2.2.1,
        ih hr hsrc.2.2.2.1 rfl, hsrc.2.2.2.2⟩
  | cyclicMutBorrow hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsub hw
      exact ⟨hsrc.1, hsrc.2.1, hrel.hasType_exact hsrc.2.2.1,
        ih hr hsrc.2.2.2.1 rfl, hsrc.2.2.2.2⟩
  | pinnedMutBorrow hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsub hw
      exact ⟨hsrc.1, hsrc.2.1, hrel.hasType_exact hsrc.2.2.1,
        ih hr hsrc.2.2.2.1 rfl, hsrc.2.2.2.2⟩
  | resLoan hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsub hw
      obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hrest⟩ := hsrc
      refine ⟨ha, hb, hab, ih hr hc rfl, hrel.compatType_exact hcp, hpf, hs, ?_, hrest⟩
      intro hvis
      obtain ⟨hd, ht, hf⟩ := hh hvis
      exact ⟨hd, hrel.hasType_exact ht, hrel.forgettable hf⟩
  | cyclicResLoan hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsub hw
      exact ⟨hsrc.1, hsrc.2.1, hsrc.2.2.1,
        ih hr hsrc.2.2.2.1 rfl, hrel.forgettable hsrc.2.2.2.2.1, hsrc.2.2.2.2.2⟩
  | activatedResLoan hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsub hw
      exact ⟨hsrc.1, hsrc.2.1, ih hr hsrc.2.2.1 rfl,
        hrel.hasType_exact hsrc.2.2.2⟩
  | activatedResBorrow hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsub hw
      exact ⟨hsrc.1, ih hr hsrc.2.1 rfl, hrel.hasType_exact hsrc.2.2⟩
  | virtualMutLoan hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsub hw
      exact ⟨ih hr hsrc.1 rfl, hsrc.2.1, hrel.hasType_exact hsrc.2.2.1,
        hsrc.2.2.2.1, hrel.forgettable hsrc.2.2.2.2.1, hsrc.2.2.2.2.2⟩
  | shrLoan hv hPi hout hw ih =>
      subst_vars
      exact ⟨hsrc.1, ih (hread.after_child rfl) hsrc.2 rfl⟩
  | bot hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsub hw
      exact ⟨hrel.forgettable hsrc.1, hrel.compatType_exact hsrc.2.1,
        ih hr hsrc.2.2.1 rfl, hsrc.2.2.2⟩
  | deadMutBorrow hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsub hw
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hf, hct, hwi⟩ := hsrc
      exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hrel.forgettable hf, hrel.compatType_exact hct,
        ih hr hwi rfl⟩
  | deadShrBorrow hv hPi hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hrel := InitialViews.of_write hr hsub hw
      obtain ⟨h₁, h₂, h₃, h₄, hf, hct, hwi⟩ := hsrc
      exact ⟨h₁, h₂, h₃, h₄, hrel.forgettable hf, hrel.compatType_exact hct, ih hr hwi rfl⟩
  | @fieldTuple source new target inner inner' vs i Pi Q hv hget hPi hout hw ih =>
      subst_vars
      obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      have hchild := Values.WellFormed.get hsrc i hi
      rw [heq] at hchild
      exact Values.WellFormed.set hsrc hi (ih hr hchild rfl)
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i Pi Q
      hv hget hPi hout hw ih =>
      subst_vars
      obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      have hrel := InitialViews.of_write hr hsub hw
      simp only [Value.WellFormed] at hsrc ⊢
      obtain ⟨T_d, hT, hshape, hαs, hτs, hbound, hcons, hnc, hlen, hcomp, htyped, hvals,
        hhead⟩ := hsrc
      have hchild := Values.WellFormed.get hvals i hi
      rw [heq] at hchild
      refine ⟨T_d, hT, hshape, hαs, hτs, hbound, hcons, hnc, by simpa using hlen, ?_, ?_,
        Values.WellFormed.set hvals hi (ih hr hchild rfl), hhead⟩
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
  | @fieldVariants source new target inner inner' T n τs vs V i Pi Q
      hv hget hPi hout hw ih =>
      subst_vars
      obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      have hrel := InitialViews.of_write hr hsub hw
      obtain ⟨hnone, ⟨T_d, hT, hn, hbc, hfields⟩, hvals⟩ := hsrc
      have hchild := Values.WellFormed.get hvals i hi
      rw [heq] at hchild
      refine ⟨hnone, ⟨T_d, hT, hn, hbc, fun τf hf => ?_⟩,
        Values.WellFormed.set hvals hi (ih hr hchild rfl)⟩
      obtain ⟨hlen, hcomp⟩ := hfields τf hf
      refine ⟨by simpa using hlen, fun k hk hk' => ?_⟩
      have hk₀ : k < vs.length := by simpa using hk
      by_cases hki : k = i
      · subst k
        have hold := hcomp i hi hk'
        rw [heq] at hold
        simpa only [List.getElem_set_self] using hrel.compatType_exact hold
      · simpa [List.getElem_set, Ne.symm hki] using hcomp k hk₀ hk'

/-- Construct a checked initial step at an arbitrary physical path. The
    replacement's actual shared link is supplied against the source, while all
    enclosing binding guards are derived, including anonymous and outer-frame
    obligations. The new pin is related to the old one, and linked, in `Env.hctx Γ Ω`,
    where the binding is well formed. -/
theorem EnvWrite.initialRefine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ'₀ τ : BC.Ty} {α : Option Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hborrow : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hsub : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ'₀ τ₀)
    (hlive : ∀ Γ', τ₀.ValidLifetimes Γ' → τ'₀.ValidLifetimes Γ')
    (hfrozen : BCValueAllFrozenDeep (Env.hctx Γ Ω) τ₀ →
      BCValueAllFrozenDeep (Env.hctx Γ Ω) τ'₀)
    (hlink : (Value.shrBorrow ℓ α₀ τ'₀ α τ).SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hwrite : EnvWrite Ω π (.shrBorrow ℓ α₀ τ'₀ α τ) Ω')
    (hfrozenΓ : BCValueAllFrozenDeep Γ τ₀ → BCValueAllFrozenDeep Γ τ'₀) :
    Refine D Δ Γ Ω Ω' := by
  have hhw : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hold := Env.wellFormed_read_at hwf.bindingsWf hborrow hwf.declsWf
  have hwtype := (hsub.wellFormedL_iff hwf.declsWf
    ((hsub.closed_iff hwf.declsWf).mpr hold.2.2.1.closed)).mpr hold.2.2.1.toL
  have hcurrent := BC.SubtypeM.trans hsub hold.2.1
  have hnewwf : BC.Ty.WellFormed D Δ.toBC τ'₀ := by
    obtain ⟨π_l, vis, β, v_l, hloan, -, hv⟩ := hlink (.base rfl rfl)
    exact SharedSubtypeVT.wellFormedWF hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf
      (hloan.append (Read.shrLoan rfl rfl (.base rfl rfl))) hwf.declsWf) hv
  have hnewlive (Γ' : BC.LftCtx)
      (hal : (Value.shrBorrow ℓ α₀ τ₀ α τ).AllValidLifetimes Γ') :
      (Value.shrBorrow ℓ α₀ τ'₀ α τ).AllValidLifetimes Γ' :=
    ⟨hal.1, hlive Γ' hal.2.1, hal.2.2⟩
  have hmbnew : (Value.shrBorrow ℓ α₀ τ'₀ α τ).MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω := by
    intro Q k β₀ β τ_p_0 τ_p c hr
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
      have hr : Read root π.projs (.shrBorrow ℓ α₀ τ₀ α τ) := by
        cases hborrow with
        | base hlook' hr =>
            have heq := Option.some.inj (hlook'.symm.trans hlook)
            simpa only [heq] using hr
      have hrel := InitialViews.of_write hr hsub hw
      have hwout := hw.initial_wellFormed hr hsub hnewwf hfrozen
        (hwf.bindingsWf _ hmem)
      have halout := (hwf.allLive_read_hctx hroot).write hw
        (hnewlive _ (hwf.allLive_read_hctx hborrow))
      have hmbout : out.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
        hw.mutBorrowLinked (hwf.mutBorrowLinked_of_envRead_hctx hroot) hmbnew
      have hsbout : out.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
        hw.sharedBorrowLinked (hwf.sharedBorrowLinked_of_envRead_hctx hroot) hlink
      have hto : out.toBC = root.toBC := hw.toBC_congr hr (by simp only [Value.toBC])
      refine .step (.initial hlook hr hsub hcurrent hw ?_
        (.base hlook (.base rfl rfl) rfl)) (.refl rfl)
      refine ⟨b, root, hget, hwout, halout, hmbout, hsbout, ?_, ?_, ?_, ?_, ?_, ?_,
        fun a ha => by rwa [hto] at ha⟩
      · intro hAnon
        exact hrel.forgettable (hinv.core.anonDroppable hmem hAnon)
      · rintro - hfold
        rw [hto, hw.initLfts_congr hr (by simp only [Value.initLfts])]
        exact hfold
      · exact hw.hidden_eq fun r hr' => by
          rw [← hr.det hr']
          simp only [Value.hidden]
      · exact hw.anchorsHidden (by simp only [Value.AnchorsHidden]) (hhw.2.2.2 _ _ hmem)
      · intro x hx
        subst hx
        rw [hto]
        exact hhw.2.2.1 x root hmem
      · intro P name w hq
        have hvf' := (show Env.VarPayloadsFrozen Γ Ω by
            simpa only [Env.consAnonList_nil] using hinv.varFrozen).initialWrite
          hwf.toWellFormed hlook hr hw hfrozenΓ
        exact hvf'.envRead (π := ⟨π.pos, P⟩) (.base (Env.lookup_update_self hlook) hq)

end BorrowCheck.LLBCA

end
