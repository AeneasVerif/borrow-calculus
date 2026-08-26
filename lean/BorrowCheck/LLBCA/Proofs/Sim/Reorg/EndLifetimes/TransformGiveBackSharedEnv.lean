import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.TransformGiveBackSharedWrite
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.TransformGiveBackAcyclic

namespace BorrowCheck.LLBCA

structure Env.SharedTransform
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop where
  sharedLoanTarget : ∀ {π : BC.Path} {ℓ : LoanId}
    {α : Option Lifetime} {inner : Value},
    EnvRead Ω π (.shrLoan ℓ α inner) →
    UsableSharedLifetime Γ α →
    ∃ π' β inner',
      EnvRead Ω' π' (.shrLoan ℓ β inner') ∧
      BC.LftLe Γ α β ∧
      Value.SharedTransform D Δ Γ inner inner'
  sharedBorrowOrigin : ∀ {π : BC.Path} {ℓ : LoanId}
    {P : Projs} {α₀ : Lifetime} {τ₀ : BC.Value}
    {β : Option Lifetime} {τ' : BC.Value},
    EnvRead Ω' π (.shrBorrow ℓ P α₀ τ₀ β τ') →
    ∃ π₀ α τ,
      EnvRead Ω π₀ (.shrBorrow ℓ P α₀ τ₀ α τ) ∧
      BC.LftLe Γ β α ∧
      BC.SharedSubtype D Δ.toBC Γ τ τ'

theorem Env.SharedTransform.refl {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormed D Δ Γ Ω) :
    Env.SharedTransform D Δ Γ Ω Ω := {
  sharedLoanTarget := by
    intro π ℓ α inner hread husable
    exact ⟨π, α, inner, hread, .refl rfl,
      Value.SharedTransform.refl (hwf.wellFormed_read
        (hread.append (.shrLoan rfl rfl (.base rfl rfl))))⟩
  sharedBorrowOrigin := by
    intro π ℓ P α₀ τ₀ β τ hread
    exact ⟨π, β, τ, hread, .refl rfl, .refl rfl⟩
}

theorem Env.SharedTransform.trans (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω₀ Ω₁ Ω₂ : Env}
    (hwf₀ : Env.WellFormed D Δ Γ Ω₀)
    (h₀₁ : Env.SharedTransform D Δ Γ Ω₀ Ω₁)
    (h₁₂ : Env.SharedTransform D Δ Γ Ω₁ Ω₂) :
    Env.SharedTransform D Δ Γ Ω₀ Ω₂ := {
  sharedLoanTarget := by
    intro π ℓ α inner hread husable
    obtain ⟨π₁, β, inner₁, hread₁, hαβ, ht₀₁⟩ :=
      h₀₁.sharedLoanTarget hread husable
    obtain ⟨π₂, γ, inner₂, hread₂, hβγ, ht₁₂⟩ :=
      h₁₂.sharedLoanTarget hread₁
        (husable.trans hαβ)
    exact ⟨π₂, γ, inner₂, hread₂,
      .trans hαβ hβγ, ht₀₁.trans ht₁₂⟩
  sharedBorrowOrigin := by
    intro π ℓ P α₀ τ₀ γ τ₂ hread₂
    obtain ⟨π₁, β, τ₁, hread₁, hγβ, hτ₁₂⟩ :=
      h₁₂.sharedBorrowOrigin hread₂
    obtain ⟨π₀, α, τ₀', hread₀, hβα, hτ₀₁⟩ :=
      h₀₁.sharedBorrowOrigin hread₁
    exact ⟨π₀, α, τ₀', hread₀,
      .trans hγβ hβα,
      BC.SharedSubtype.trans hD
        (hwf₀.readValue hread₀).2.2.2 hτ₀₁ hτ₁₂⟩
}

theorem Env.wellFormed_read_of_bindings {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env}
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ)
    {π : BC.Path} {v : Value}
    (hread : EnvRead Ω π v) :
    v.WellFormed D Δ Γ := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hv⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot := hwf p (List.mem_of_getElem? hp)
      rw [hv] at hroot
      exact hroot.read hinner

theorem EnvWrite.sharedLoanTarget_outside {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p q : BC.Path} {old new : Value}
    (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ)
    (hchanged : EnvRead Ω p old)
    (hwrite : EnvWrite Ω p new Ω')
    (hlocal : Value.SharedTransform D Δ Γ old new)
    (htargetRootWf : ∀ {root target : Value},
      Ω.lookup p.pos = some root →
      Write root p.projs new target →
      target.WellFormed D Δ Γ)
    {ℓ : LoanId} {α : Option Lifetime} {inner : Value}
    (hloan : EnvRead Ω q (.shrLoan ℓ α inner))
    (hnotInside : ¬ BC.Path.IsPrefix p q) :
    ∃ inner',
      EnvRead Ω' q (.shrLoan ℓ α inner') ∧
      Value.SharedTransform D Δ Γ inner inner' := by
  rcases Classical.em (BC.Path.IsPrefix q p) with
    hancestor | hancestor
  · obtain ⟨S, hprojs⟩ := hancestor.2
    have hS : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hprojs
      exact hnotInside
        ⟨hancestor.1.symm, hprojs ▸ List.prefix_rfl⟩
    cases hwrite with
    | @base root root' hlook hwriteValue hΩ =>
        subst Ω'
        cases hchanged with
        | @base changedRoot hlookChanged hreadChanged =>
            have hrootChanged : changedRoot = root :=
              Option.some.inj (hlookChanged.symm.trans hlook)
            subst changedRoot
            cases hloan with
            | @base loanRoot hlookLoan hreadLoan =>
                have hpos : p.pos = q.pos := hancestor.1.symm
                rw [hpos, hlookLoan] at hlook
                injection hlook
                subst root
                rw [← hprojs] at hwriteValue hreadChanged
                obtain ⟨oldAtLoan, targetAtLoan,
                    hreadAtLoan, hwriteAtLoan, hwriteOuter⟩ :=
                  Write.split hwriteValue
                have hold := Read.det hreadAtLoan hreadLoan
                subst oldAtLoan
                cases hwriteAtLoan with
                | @shrLoan sourceValue newValue targetValue
                    sourceInner targetInner k β P Pi
                    hsource hP htarget hinnerWrite =>
                    injection hsource
                    subst_vars
                    obtain ⟨mid, hchangedHead, hchangedTail⟩ :=
                      hreadChanged.split
                    have hmid := Read.det hchangedHead hreadLoan
                    subst mid
                    rw [Read.cons_iff] at hchangedTail
                    obtain ⟨child, hchild, hinnerRead⟩ :=
                      hchangedTail
                    simp only [Value.childAt,
                      Option.some.injEq] at hchild
                    subst child
                    have hsourceInnerWf :=
                      Env.wellFormed_read_of_bindings hwf
                        (EnvRead.base
                          (π := q ++ [BC.PathElem.loan]) hlookLoan
                          (hreadLoan.append
                            (.shrLoan rfl rfl (.base rfl rfl))))
                    have htargetRoot :=
                      htargetRootWf (by
                        rw [hpos]
                        exact hlookLoan)
                        (by simpa [hprojs] using hwriteValue)
                    have htargetInnerWf :=
                      htargetRoot.read
                        ((Write.readback hwriteOuter).append
                          (.shrLoan rfl rfl (.base rfl rfl)))
                    have htargetLook :
                        (Ω.update p.pos root').lookup q.pos =
                          some root' := by
                      have hlookP :
                          Ω.lookup p.pos = some loanRoot := by
                        rw [hpos]
                        exact hlookLoan
                      rw [← hpos]
                      exact Env.lookup_update_self hlookP
                    exact ⟨targetInner,
                      EnvRead.base htargetLook
                        (Write.readback hwriteOuter),
                      Value.sharedTransform_write hD
                        hsourceInnerWf htargetInnerWf
                        hinnerRead hinnerWrite hlocal⟩
                | var hsource hP htarget hinner => cases hsource
                | base hP htarget => exact (hS hP).elim
                | derefBox hsource hP htarget hinner => cases hsource
                | derefMutBorrow hsource hP htarget hinner =>
                    cases hsource
                | deadMutBorrow hsource hP htarget hinner =>
                    cases hsource
                | deadShrBorrow hsource hP htarget hinner =>
                    cases hsource
                | virtualMutLoan hsource hP htarget hinner =>
                    cases hsource
                | fakeMutLoan hsource hP htarget hinner =>
                    cases hsource
                | bot hsource hP htarget hinner => cases hsource
                | fieldTuple hsource hlookup hP htarget hinner =>
                    cases hsource
                | fieldAdt hsource hlookup hP htarget hinner =>
                    cases hsource
  · have hdisj : BC.Path.Disjoint p q :=
      ⟨hnotInside, hancestor⟩
    exact ⟨inner,
      (EnvWrite.read_disjoint hwrite hdisj).mpr hloan,
      Value.SharedTransform.refl (Env.wellFormed_read_of_bindings hwf
        (hloan.append (.shrLoan rfl rfl (.base rfl rfl))))⟩

theorem Env.SharedTransform.giveBack {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : BC.Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {α_b β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
    {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω)
    (hwf₁ : ∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ Γ)
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hdisj : BC.Path.Disjoint π_l π_b)
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hborrowTransform :
      Value.SharedTransform D Δ Γ
        (.mutBorrow ℓ₀ α₀ α_b τ_p source)
        (.deadMutBorrow none τ_p τ_c none))
    (hloanTransform :
      Value.SharedTransform D Δ Γ
        (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs)
        (if vis_l then Value.fakeMutLoan β target else target))
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (htargetRootWf_b : ∀ {root out : Value},
      Ω.lookup π_b.pos = some root →
      Write root π_b.projs
        (.deadMutBorrow none τ_p τ_c none) out →
      out.WellFormed D Δ Γ)
    (htargetRootWf_l : ∀ {root out : Value},
      Ω₁.lookup π_l.pos = some root →
      Write root π_l.projs
        (if vis_l then Value.fakeMutLoan β target else target) out →
      out.WellFormed D Δ Γ) :
    Env.SharedTransform D Δ Γ Ω Ω₂ := {
  sharedLoanTarget := by
    intro π ℓ α inner hread husable
    by_cases hprefix : BC.Path.IsPrefix π_b π
    · have hneq : π ≠ π_b := by
        intro heq
        subst π
        have hvalue := EnvRead.det hborrow hread
        simp at hvalue
      obtain ⟨Q, hpath, hinnerRead⟩ :=
        hborrow.mutBorrow_prefix_inner hread hprefix hneq
      obtain ⟨Q', γ, inner', htarget, hbranches,
          hle, hsteps⟩ :=
        hlinks.sharedLoanTargets.read hinnerRead husable
      have hinnerWf :=
        hwf.wellFormed_read
          (hborrow.append
            (.derefMutBorrow rfl rfl
              (hinnerRead.append
                (.shrLoan rfl rfl (.base rfl rfl)))))
      exact ⟨π_l ++ (if vis_l then BC.PathElem.loan :: Q' else Q'),
        γ, inner',
        hwrite_l.read_written.append
          (Read.givenBack_inner_intro htarget),
        hle, hsteps.toSharedTransform hwf.declsWf hinnerWf⟩
    · obtain ⟨inner₁, hread₁, ht₀₁⟩ :=
        hwrite_b.sharedLoanTarget_outside
          hwf.declsWf hwf.bindingsWf hborrow hborrowTransform
          htargetRootWf_b hread hprefix
      have hloan₁ :=
        (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
      have hnotInside : ¬ BC.Path.IsPrefix π_l π := by
        intro hp
        have heq :=
          hloan₁.mutLoan_prefix_eq hread₁ hp
        have hvalue := heq.2
        simp at hvalue
      obtain ⟨inner₂, hread₂, ht₁₂⟩ :=
        hwrite_l.sharedLoanTarget_outside
          hwf.declsWf hwf₁ hloan₁ hloanTransform
          htargetRootWf_l hread₁ hnotInside
      exact ⟨π, α, inner₂, hread₂,
        .refl rfl, ht₀₁.trans ht₁₂⟩
  sharedBorrowOrigin := by
    intro π ℓ P α₀ τ₀ β' τ' hread
    obtain ⟨π₀, α, τ, hsource, hle, hsub, hreturned⟩ :=
      Env.giveBack_shrBorrowOrigin hborrow hwrite_b hwrite_l
        hlinks hread
    exact ⟨π₀, α, τ, hsource, hle, hsub⟩
}

def Env.AllShrBorrowFixedLive
    (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ {π : BC.Path} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value},
    EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
    BC.LftLive Γ α₀

theorem PlaceEval.retargetSharedEnv {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hΓ : LftCtxWellFormed Γ)
    (hwf : Env.WellFormed D Δ Γ Ω)
    (htransform : Env.SharedTransform D Δ Γ Ω Ω')
    {π π_out ρ : BC.Path} {v out : Value}
    {P : Projs} {δ : Lifetime}
    (hpe : PlaceEval Γ Ω π v P (.deref δ) out π_out)
    (hroot : EnvRead Ω ρ v)
    (hδ : BC.LftLive Γ δ)
    (pre' : BC.Path) :
    ∃ out' π',
      PlaceEval Γ Ω' pre' v P (.deref δ) out' π' ∧
      (out.WellFormed D Δ Γ →
        out'.WellFormed D Δ Γ ∧
        ∀ {τ : BC.Value},
          SharedSubtypeVT D Δ Γ out τ →
          SharedSubtypeVT D Δ Γ out' τ) := by
  generalize hcapa : Capa.deref δ = capa at hpe
  induction hpe generalizing ρ pre' with
  | base hP hout =>
      exact ⟨_, pre', .base hP hout,
        fun hwf => ⟨hwf, fun hview => hview⟩⟩
  | derefBox hsource hP hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.derefBox rfl rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [BC.PathElem.deref]) hcapa
      exact ⟨out', π', .derefBox rfl hP hpe', hpres⟩
  | derefMutBorrow hsource hP hallow hinner ih =>
      rcases hallow with hmut | himmut | hnoShr
      · rw [hmut] at hcapa
        cases hcapa
      · rw [himmut] at hcapa
        cases hcapa
      · rw [hnoShr] at hcapa
        cases hcapa
  | derefMutBorrowDerefCapa hsource hP hk hle hinner ih =>
      have heq : Capa.deref δ = Capa.deref _ :=
        hcapa.trans hk
      injection heq
      subst_vars
      have hroot' := hroot.append
        (.derefMutBorrow rfl rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [BC.PathElem.deref]) hcapa
      exact ⟨out', π',
        .derefMutBorrowDerefCapa rfl rfl rfl hle hpe',
        hpres⟩
  | @derefShrBorrow π π_out π_inner v v_l out
      ℓ P_b α₀ τ₀ α β τ P' P_k capa
      hsource hloan hPk hallow hinner ih =>
      subst hsource
      obtain ⟨π_l, π_a, β₀, v_l₀, v_a,
          hloan₀, hα₀β₀, hpe₀, hshared⟩ :=
        hwf.sbToSl hroot
      have hloanPath : π_out = π_l :=
        hwf.slUnique hloan₀ hloan
      subst π_out
      have hloanValue := EnvRead.det hloan₀ hloan
      injection hloanValue
      subst_vars
      have hα₀Live : BC.LftLive Γ α₀ := by
        rcases hallow with himmut | ⟨γ₀, hk, hle⟩
        · cases himmut
        · injection hk
          subst_vars
          exact hΓ.2 _ _ hδ hle
      have husable :
          UsableSharedLifetime Γ β₀ :=
        ⟨α₀, hα₀Live, hα₀β₀⟩
      obtain ⟨π_l', γ, v_l', hloan',
          hβγ, hvalueTransform⟩ :=
        htransform.sharedLoanTarget hloan₀ husable
      have hrootLoan := hloan₀.append
        (.shrLoan rfl rfl (.base rfl rfl))
      obtain ⟨mid, π_mid, hmid, hpres₀⟩ :=
        ih hrootLoan (π_l' ++ [BC.PathElem.loan]) rfl
      obtain ⟨out', π', hout, hpres₁⟩ :=
        hvalueTransform.placeDeref hδ hmid
      exact ⟨out', π',
        .derefShrBorrow rfl hloan' rfl hallow hout,
        fun hwfOut => by
          obtain ⟨hwfMid, hviews₀⟩ := hpres₀ hwfOut
          obtain ⟨hwfOut', hviews₁⟩ := hpres₁ hwfMid
          exact ⟨hwfOut', fun hview =>
            hviews₁ (hviews₀ hview)⟩⟩
  | enterDeadMutBorrow hsource hallow hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.deadMutBorrow rfl rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [BC.PathElem.bot]) hcapa
      exact ⟨out', π',
        .enterDeadMutBorrow rfl hallow hpe', hpres⟩
  | enterDeadShrBorrow hsource hallow hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.deadShrBorrow rfl rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [BC.PathElem.bot]) hcapa
      exact ⟨out', π',
        .enterDeadShrBorrow rfl hallow hpe', hpres⟩
  | enterSharedLoan hsource hk hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.shrLoan rfl rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [BC.PathElem.loan]) hcapa
      exact ⟨out', π',
        .enterSharedLoan rfl hk hpe', hpres⟩
  | enterVirtualMutLoan hsource hallow hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.virtualMutLoan rfl rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [BC.PathElem.loan]) hcapa
      exact ⟨out', π',
        .enterVirtualMutLoan rfl hallow hpe', hpres⟩
  | enterFakeMutLoan hsource hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.fakeMutLoan rfl rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [BC.PathElem.loan]) hcapa
      exact ⟨out', π',
        .enterFakeMutLoan rfl hpe', hpres⟩
  | enterVirtualBottom hsource hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.bot rfl rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [BC.PathElem.bot]) hcapa
      exact ⟨out', π',
        .enterVirtualBottom rfl hpe', hpres⟩
  | @fieldTuple _ _ _ component _ values index _ Q _
      hsource hlookup hP hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.fieldTuple rfl hlookup rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [BC.PathElem.field _]) hcapa
      exact ⟨out', π',
        .fieldTuple rfl hlookup hP hpe', hpres⟩

  | @fieldAdt _ _ _ component _ _ _ _ _ _ values index _ Q _
      hsource hlookup hP hinner ih =>
      subst hsource
      have hroot' := hroot.append
        (.fieldAdt rfl hlookup rfl (.base rfl rfl))
      obtain ⟨out', π', hpe', hpres⟩ :=
        ih hroot' (pre' ++ [BC.PathElem.field _]) hcapa
      exact ⟨out', π',
        .fieldAdt rfl hlookup hP hpe', hpres⟩
theorem Env.SharedTransform.sbToSl {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (htransform : Env.SharedTransform D Δ Γ Ω Ω')
    (hΓ : LftCtxWellFormed Γ)
    (hwf : Env.WellFormed D Δ Γ Ω)
    (hlive : ∀ {π π' : BC.Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α α' : Option Lifetime} {τ τ' : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
      EnvRead Ω' π' (.shrBorrow ℓ P α₀ τ₀ α' τ') →
      BC.LftLive Γ α₀) :
    ∀ {π_b' : BC.Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α' : Option Lifetime} {τ' : BC.Value},
      EnvRead Ω' π_b'
        (.shrBorrow ℓ P α₀ τ₀ α' τ') →
      ∃ (π_l' π_a' : BC.Path) (β' : Option Lifetime)
        (v_l' v_a' : Value),
        EnvRead Ω' π_l' (.shrLoan ℓ β' v_l') ∧
        BC.LftLe Γ (some α₀) β' ∧
        PlaceEval Γ Ω' (π_l' ++ [BC.PathElem.loan])
          v_l' P (.deref α₀) v_a' π_a' ∧
        SharedSubtypeVT D Δ Γ v_a' τ₀ := by
  intro π_b' ℓ P α₀ τ₀ α' τ' hborrow'
  obtain ⟨π_b, α, τ, hborrow, hα'α, hττ'⟩ :=
    htransform.sharedBorrowOrigin hborrow'
  obtain ⟨π_l, π_a, β, v_l, v_a,
      hloan, hα₀β, hpe, hshared⟩ :=
    hwf.sbToSl hborrow
  have husable : UsableSharedLifetime Γ β :=
    ⟨α₀, hlive hborrow hborrow', hα₀β⟩
  obtain ⟨π_l', γ, v_l', hloan', hβγ, hvalueTransform⟩ :=
    htransform.sharedLoanTarget hloan husable
  have hrootLoan := hloan.append
    (.shrLoan rfl rfl (.base rfl rfl))
  obtain ⟨mid, π_mid, hmid, hpres₀⟩ :=
    hpe.retargetSharedEnv hΓ hwf htransform
        hrootLoan (hlive hborrow hborrow')
        (π_l' ++ [BC.PathElem.loan])
  obtain ⟨v_a', π_a', hpe', hpres₁⟩ :=
    hvalueTransform.placeDeref (hlive hborrow hborrow') hmid
  obtain ⟨ρ_a, hread_a⟩ :=
    hpe.outputEnvRead hrootLoan
  have hwf_a := hwf.wellFormed_read hread_a
  obtain ⟨hwf_mid, hviews₀⟩ := hpres₀ hwf_a
  obtain ⟨hwf_a', hviews₁⟩ := hpres₁ hwf_mid
  exact ⟨π_l', π_a', γ, v_l', v_a',
    hloan', .trans hα₀β hβγ,
    hpe', hviews₁ (hviews₀ hshared)⟩

end BorrowCheck.LLBCA
