import BorrowCheck.LLBCA.Proofs.Sim.Contracts
import BorrowCheck.LLBCA.Proofs.Sim.Access
import BorrowCheck.LLBCA.Proofs.Sim.Write
import BorrowCheck.LLBCA.Proofs.Sim.MoveReloc
import BorrowCheck.LLBCA.Proofs.Sim.Operand.TupleWf
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess
import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
import BorrowCheck.LLBCA.Proofs.Subtyping.SharedSubtypeTrans

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem List.mem_of_mem_set_named
    {bindings : List (TypedBinder × Value)}
    {i : Nat} {b b' : TypedBinder} {old new v' : Value}
    {x : String}
    (hget : bindings[i]? = some (b, old))
    (hb : b.binder = .named x)
    (hmem : (b', v') ∈ bindings.set i (b, new))
    (hanon : b'.binder = .anon) :
    (b', v') ∈ bindings := by
  induction bindings generalizing i with
  | nil => simp at hget
  | cons head tail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst head
          simp only [List.set_cons_zero,
            List.mem_cons] at hmem ⊢
          rcases hmem with heq | hmem
          · injection heq with hb'
            subst b'
            simp [hb] at hanon
          · exact Or.inr hmem
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ,
            List.mem_cons] at hmem ⊢
          rcases hmem with heq | hmem
          · exact Or.inl heq
          · exact Or.inr (ih hget hmem)

theorem Env.AnonDroppable.write_place {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v nv : Value} {π : BC.Path}
    (hdrop : Env.AnonDroppable Γ Ω)
    (hpl : Place Γ Ω p .mut v π)
    (hwr : EnvWrite Ω π nv Ω') :
    Env.AnonDroppable Γ Ω' := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi, hpath, hread⟩ :=
        placeEval_mut_read hpe rfl
      cases hwr with
      | @base old out hlook_w hwrite hΩ =>
          subst hΩ
          simp only [List.nil_append] at hpath
          obtain ⟨rfl, rfl⟩ := hpath
          obtain ⟨⟨b, old⟩, hget, hvalue⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hvalue
          have hb : b.binder = .named p.var := by
            rw [Env.findVarPos,
              List.findIdx?_eq_some_iff_getElem] at hfind
            obtain ⟨hlt, hp, _⟩ := hfind
            have hentry := Option.some.inj
              ((List.getElem?_eq_getElem hlt).symm.trans hget)
            rw [hentry] at hp
            simpa using hp
          intro b' v' hmem hanon
          apply hdrop
          · unfold Env.update at hmem
            rw [hget] at hmem
            exact List.mem_of_mem_set_named
              hget hb hmem hanon
          · exact hanon

theorem opLit_sim_held {Γ : LftCtx} {held : List Value}
    {Ω : Env} {lv : Literal}
    (hinv : Env.CoreSimInvariant Γ held Ω) :
    CoreOpSimHeld Γ held Ω (.lit lv) lv.toType Ω.toBC := by
  obtain ⟨hwf, hanon⟩ := hinv
  refine ⟨Ω, .lit lv, EvalOp.lit rfl rfl rfl, ?_, rfl,
    ToBC.lit rfl rfl⟩
  refine ⟨?_, hanon⟩
  simpa [Env.consAnonList] using
    wf_consAnon_loanFree hwf rfl (by trivial) (by trivial)

theorem opMove_sim_held {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ : BC.Value}
    {π : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.CoreSimInvariant Γ held Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ π)
    (hmv : τ.isMoveable = true)
    (hwr : BC.EnvWrite Ω.toBC π (.bot τ) Ω_r') :
    CoreOpSimHeld Γ held Ω (.move p) τ Ω_r' := by
  obtain ⟨hwf, hanon⟩ := hinv
  obtain ⟨i_r, Pi⟩ := π
  obtain ⟨v, i_l, hpl_base, hto, hal⟩ :=
    access_toBC_mut_held hwf hacc
  have hpl := place_mut_lift (held := held) hpl_base
  have hmv_v : v.isMoveable = true := by
    rw [toBC_isMoveable hto]
    exact hmv
  obtain ⟨Ω_full', hwl⟩ :=
    writeExists_of_place hpl (.bot none τ)
  obtain ⟨Ω', hΩ', hwl_base⟩ := envWrite_consAnonList_inv hwl
  subst hΩ'
  have hacc_full :
      BC.EnvAccess Γ (Env.consAnonList held Ω).toBC
        p .mut τ ⟨i_r, Pi⟩ := by
    simpa using hacc
  have hwr_full :
      BC.EnvWrite (Env.consAnonList held Ω).toBC
        ⟨i_r, Pi⟩ (.bot τ) Ω_r' := by
    simpa using hwr
  have hto_env :=
    envWrite_toBC hpl hacc_full hwl hwr_full (ToBC.bot rfl rfl)
  refine ⟨Ω', v,
    EvalOp.move rfl hpl hmv_v hto .refl hwl, ?_, ?_, hto⟩
  · exact ⟨wf_move_relocate hwf hpl hto hwl hacc.bot_not_mem,
      hanon.write_place hpl_base hwl_base⟩
  · simpa using hto_env

private theorem Env.WellFormedAndLive.wellFormed_of_envRead_current
    {Γ : LftCtx} {Ω : Env} {π : BC.Path} {v : Value}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hread : EnvRead Ω π v) :
    v.WellFormed Γ := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨binding, hget, hvalue⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot := hwf.bindingsWf binding
        (List.mem_of_getElem? hget)
      rw [hvalue] at hroot
      exact hroot.read hinner

private theorem consAnon_shrBorrow_read_current
    {Ω : Env} {head r : Value} {π : BC.Path}
    (hread : EnvRead (Env.consAnon head Ω) π r) :
    (π.pos = 0 ∧ Read head π.projs r) ∨
    ∃ ρ : BC.Path,
      π = ⟨ρ.pos + 1, ρ.projs⟩ ∧ EnvRead Ω ρ r := by
  obtain ⟨i, Q⟩ := π
  cases i with
  | zero =>
      rw [consAnon_envRead_zero] at hread
      exact Or.inl ⟨rfl, hread⟩
  | succ i =>
      rw [consAnon_envRead_succ] at hread
      exact Or.inr ⟨⟨i, Q⟩, rfl, hread⟩

theorem wf_consAnon_shrBorrow_existing_current
    {Γ : LftCtx} {Ω : Env}
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hwt : Value.WellFormed Γ
      (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hal : Value.AllValidLifetimes Γ
      (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hmatch : ∃ (π_l π' : BC.Path) (β : Option Lifetime)
      (v_l v' : Value),
      EnvRead Ω π_l (.shrLoan ℓ β v_l) ∧
      BC.LftLe Γ (some α₀) β ∧
      PlaceEval Γ Ω (π_l ++ [BC.PathElem.loan])
        v_l P (.deref α₀) v' π' ∧
      SharedSubtypeVT Γ v' τ₀) :
    Env.WellFormedAndLive Γ
      (Env.consAnon (.shrBorrow ℓ P α₀ τ₀ α τ) Ω) := by
  let head := Value.shrBorrow ℓ P α₀ τ₀ α τ
  refine {
    lftWf := hwf.lftWf
    bindingsWf := ?_
    mlToMb := ?_
    mbToMl := ?_
    mlUnique := ?_
    mbUnique := ?_
    slUnique := ?_
    sbToSl := ?_
    allLive := ?_
  }
  · intro binding hmem
    simp only [Env.consAnon, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hwt
    · exact hwf.bindingsWf binding hmem
  · intro π_l k α_l₀ α_l τ_f τs hread
    rcases consAnon_shrBorrow_read_current hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · cases hzero.2 <;> simp_all
    · subst π_l
      obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur,
          hborrow, hdisjoint, hrelated⟩ :=
        hwf.mlToMb hsource
      exact ⟨⟨π_b.pos + 1, π_b.projs⟩,
        α_b₀, α_b, τ_p, v_cur,
        (consAnon_envRead_succ (v := head)).mpr hborrow,
        Path.disjoint_succ.mpr hdisjoint, hrelated⟩
  · intro π_b k α_b₀ α_b τ_p v_cur hread
    rcases consAnon_shrBorrow_read_current hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · cases hzero.2 <;> simp_all
    · subst π_b
      obtain ⟨π_l, α_l₀, α_l, τ_f, τs,
          hloan, hdisjoint, hrelated⟩ :=
        hwf.mbToMl hsource
      exact ⟨⟨π_l.pos + 1, π_l.projs⟩,
        α_l₀, α_l, τ_f, τs,
        (consAnon_envRead_succ (v := head)).mpr hloan,
        Path.disjoint_succ.mpr hdisjoint, hrelated⟩
  · intro π π' k α₀ α α'₀ α' τ_f τ'_f τs τs'
      hread hread'
    rcases consAnon_shrBorrow_read_current hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · cases hzero.2 <;> simp_all
    · rcases consAnon_shrBorrow_read_current hread' with
        hzero' | ⟨ρ', hpath', hsource'⟩
      · cases hzero'.2 <;> simp_all
      · subst π
        subst π'
        have heq := hwf.mlUnique hsource hsource'
        subst ρ'
        rfl
  · intro π π' k α₀ α'₀ α α' τ_p τ'_p v v'
      hread hread'
    rcases consAnon_shrBorrow_read_current hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · cases hzero.2 <;> simp_all
    · rcases consAnon_shrBorrow_read_current hread' with
        hzero' | ⟨ρ', hpath', hsource'⟩
      · cases hzero'.2 <;> simp_all
      · subst π
        subst π'
        have heq := hwf.mbUnique hsource hsource'
        subst ρ'
        rfl
  · intro π π' k β β' v v' hread hread'
    rcases consAnon_shrBorrow_read_current hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · cases hzero.2 <;> simp_all
    · rcases consAnon_shrBorrow_read_current hread' with
        hzero' | ⟨ρ', hpath', hsource'⟩
      · cases hzero'.2 <;> simp_all
      · subst π
        subst π'
        have heq := hwf.slUnique hsource hsource'
        subst ρ'
        rfl
  · intro π_b k Q β₀ σ₀ β σ hread
    rcases consAnon_shrBorrow_read_current hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · cases hzero.2 with
      | base hQ hvalue =>
          obtain ⟨pos, projs⟩ := π_b
          simp only at hzero hQ
          have hprojs := hQ
          injection hvalue with hk hQ hβ₀ hσ₀ hβ hσ
          subst_vars
          obtain ⟨π_l, π', γ, v_l, v',
              hloan, hle, hpe, hshared⟩ := hmatch
          have hpe' := hpe.consAnon
            (v₀ := Value.shrBorrow k Q β₀ σ₀ β σ)
          rw [hzero.1, hprojs]
          exact ⟨⟨π_l.pos + 1, π_l.projs⟩,
            shiftPath π', γ, v_l, v',
            (consAnon_envRead_succ
              (v := Value.shrBorrow k Q β₀ σ₀ β σ)).mpr hloan,
            by
              exact ⟨fun hprefix => by
                simp [BC.Path.IsPrefix] at hprefix,
                fun hprefix => by
                  simp [BC.Path.IsPrefix] at hprefix⟩,
            hle, by
              change PlaceEval Γ
                (Env.consAnon
                  (Value.shrBorrow k Q β₀ σ₀ β σ) Ω)
                ⟨π_l.pos + 1,
                  π_l.projs ++ [BC.PathElem.loan]⟩
                v_l Q (.deref β₀) v' (shiftPath π')
              simpa [shiftPath] using hpe',
            hshared⟩
      | derefBox hv _ _ => simp at hv
      | derefMutBorrow hv _ _ => simp at hv
      | deadMutBorrow hv _ _ => simp at hv
      | deadShrBorrow hv _ _ => simp at hv
      | virtualMutLoan hv _ _ => simp at hv
      | fakeMutLoan hv _ _ => simp at hv
      | bot hv _ _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | fieldFst hv _ _ => simp at hv
      | fieldSnd hv _ _ => simp at hv
    · subst π_b
      obtain ⟨π_l, π', γ, v_l, v',
          hloan, hdisjoint, hle, hpe, hshared⟩ :=
        hwf.sbToSl hsource
      exact ⟨⟨π_l.pos + 1, π_l.projs⟩,
        shiftPath π', γ, v_l, v',
        (consAnon_envRead_succ (v := head)).mpr hloan,
        Path.disjoint_succ.mpr hdisjoint, hle,
        by
          change PlaceEval Γ (Env.consAnon head Ω)
            ⟨π_l.pos + 1,
              π_l.projs ++ [BC.PathElem.loan]⟩
            v_l Q (.deref β₀) v' (shiftPath π')
          simpa [head, shiftPath] using
            hpe.consAnon (v₀ := head),
        hshared⟩
  · intro binding hmem
    simp only [Env.consAnon, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hal
    · exact hwf.allLive binding hmem

def Value.ExactCopyResult
    (Γ : LftCtx) (Ω : Env) (source : Value)
    (targetTy : BC.Value) : Prop :=
  ∃ target : Value,
    Copy Γ source target ∧
    ToBC target targetTy ∧
    Env.WellFormedAndLive Γ (Env.consAnon target Ω)

theorem Value.exactCopy
    {Γ : LftCtx} {Ω : Env} {ρ : BC.Path}
    {v : Value} {τ τ' : BC.Value}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hread : EnvRead Ω ρ v)
    (hto : ToBC v τ)
    (hcp : BC.Copy τ τ') :
    Value.ExactCopyResult Γ Ω v τ' := by
  induction hcp generalizing Ω ρ v with
  | lit hτ hτ' =>
      subst hτ
      subst hτ'
      cases hto with
      | lit hv htype =>
          subst hv
          injection htype with hlit
          subst hlit
          exact ⟨.lit _, .lit rfl rfl, .lit rfl rfl,
            wf_consAnon_loanFree hwf rfl
              (by trivial) (by trivial)⟩
      | pair _ htype _ _ => simp at htype
      | mutLoan _ htype => simp at htype
      | mutBorrow _ _ htype => simp at htype
      | deadMutBorrow _ htype => simp at htype
      | virtualMutLoan _ htype => simp at htype
      | fakeMutLoan _ _ htype => simp at htype
      | shrLoan _ _ htype => simp at htype
      | shrBorrow _ htype => simp at htype
      | deadShrBorrow _ htype => simp at htype
      | box _ _ htype => simp at htype
      | bot _ htype => simp at htype
  | @shrBorrow source target α τ hsource htarget =>
      subst source
      subst target
      rcases toBC_shrBorrow_inv hto with
        ⟨ℓ, P, α₀, τ₀, hvalue⟩ |
        ⟨v_inner, hvalue⟩
      · subst v
        have hwt := hwf.wellFormed_of_envRead_current hread
        have hal := hwf.allLive_of_envRead hread
        obtain ⟨π_l, π', β, v_l, v',
            hloan, hdisjoint, hle, hpe, hshared⟩ :=
          hwf.sbToSl hread
        let copied :=
          Value.shrBorrow ℓ P α τ (some α) τ
        have hcopy : Copy Γ
            (.shrBorrow ℓ P α₀ τ₀ (some α) τ) copied :=
          .shrBorrow rfl rfl hwt.2 hwt.1
        have hwtCopied : copied.WellFormed Γ :=
          ⟨.refl rfl, .refl rfl⟩
        have halCopied : copied.AllValidLifetimes Γ :=
          ⟨hal.2.2.1, hal.2.2.2,
            by simpa using hal.2.2.1, hal.2.2.2⟩
        have hrootLoan := hloan.append
          (Read.shrLoan rfl rfl (Read.base rfl rfl))
        obtain ⟨ρ_out, hreadOut⟩ :=
          hpe.outputEnvRead hrootLoan
        have hwfOut :=
          hwf.wellFormed_of_envRead_current hreadOut
        have hsharedCopied : SharedSubtypeVT Γ v' τ :=
          SharedSubtypeVT.trans hwfOut hshared hwt.2
        exact ⟨copied, hcopy, .shrBorrow rfl rfl,
            wf_consAnon_shrBorrow_existing_current
              hwf hwtCopied halCopied
              ⟨π_l, π', β, v_l, v', hloan,
                .trans hwt.1 hle,
                hpe.deref_mono hwt.1,
                hsharedCopied⟩⟩
      · subst v
        have hwt := hwf.wellFormed_of_envRead_current hread
        have hal := hwf.allLive_of_envRead hread
        have hnone :=
          hwt.deadShrBorrow_lifetime_eq_none
            hwf.lftWf hal
        simp at hnone
  | pair hsource htarget hcp₁ hcp₂ ih₁ ih₂ =>
      subst hsource
      subst htarget
      obtain ⟨v₁, v₂, hvalue, hto₁, hto₂⟩ :=
        toBC_pair_inv hto
      subst v
      have hread₁ := hread.append
        (Read.fieldFst rfl rfl (Read.base rfl rfl))
      have hread₂ := hread.append
        (Read.fieldSnd rfl rfl (Read.base rfl rfl))
      obtain ⟨v'₁, hcopy₁, hto'₁, hwf₁⟩ :=
        ih₁ hwf hread₁ hto₁
      have hread₂' :
          EnvRead (Env.consAnon v'₁ Ω)
            ⟨ρ.pos + 1, ρ.projs ++ [.snd]⟩ v₂ :=
        (consAnon_envRead_succ (v := v'₁)).mpr hread₂
      obtain ⟨v'₂, hcopy₂, hto'₂, hwf₂⟩ :=
        ih₂ hwf₁ hread₂' hto₂
      exact ⟨.pair v'₁ v'₂,
        .pair rfl rfl hcopy₁ hcopy₂,
        .pair rfl rfl hto'₁ hto'₂,
        wf_pair_of_stack hwf₂⟩
  | shrLoan hsource hinner ih =>
      subst hsource
      obtain ⟨ℓ, v_inner, hvalue, htoInner⟩ :=
        toBC_shrLoan_inv hto
      subst v
      have hreadInner := hread.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        ih hwf hreadInner htoInner
      exact ⟨target, .shrLoan rfl hcopy,
        htoTarget, hinvariant⟩

private theorem BC.SharedSubtype.usableMutLoan_not_copy
    {Γ : LftCtx} {α : Option Lifetime} {τ σ σ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hnotDead : ¬ BC.LftDead Γ α)
    (hsub : BC.SharedSubtype Γ (.mutLoan α τ) σ)
    (hal : BC.Value.AllLive Γ σ)
    (hcp : BC.Copy σ σ') :
    False := by
  cases hsub with
  | mutLoanDeadLeft hsource htarget hdead hinner =>
      injection hsource
      subst_vars
      exact hnotDead hdead
  | shrLoanDeadRight hsource htarget hdead hinner =>
      cases hcp with
      | shrLoan hcopySource hcopyInner =>
          injection htarget.symm.trans hcopySource
          subst_vars
          exact BC.SharedSubtype.usableMutLoan_not_copy
            hΓ hnotDead hinner hal.2 hcopyInner
      | lit hcopySource hcopyTarget => simp_all
      | shrBorrow hcopySource hcopyTarget => simp_all
      | pair hcopySource hcopyTarget hleft hright => simp_all
  | @shrBorrowDeadRight _ _ _ β σ htarget hdead hcompat =>
      cases hcp with
      | @shrBorrow _ _ δ τ hcopySource hcopyTarget =>
          injection htarget.symm.trans hcopySource
          subst_vars
          have hlive : BC.LftLive Γ δ := by
            simpa [BC.LftLiveOpt] using hal.1
          exact (hΓ.not_live_of_dead hdead hlive).elim
      | lit hcopySource hcopyTarget => simp_all
      | pair hcopySource hcopyTarget hleft hright => simp_all
      | shrLoan hcopySource hcopyInner => simp_all
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | pair | bot |
      mutBorrowDeadRight | shrLoanLeft | mutLoanRight =>
      cases hcp with
      | lit _ _ => simp_all
      | shrBorrow _ _ => simp_all
      | pair _ _ _ _ => simp_all
      | shrLoan _ _ => simp_all
termination_by sizeOf σ
decreasing_by
  subst_vars
  simp
  omega

theorem Value.sharedCopy
    {Γ : LftCtx} {Ω : Env} {ρ : BC.Path}
    {v : Value} {τ τ' : BC.Value}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hread : EnvRead Ω ρ v)
    (hal : Value.AllLive Γ v)
    (hrel : SharedSubtypeVT Γ v τ)
    (halτ : BC.Value.AllLive Γ τ)
    (hcp : BC.Copy τ τ') :
    Value.ExactCopyResult Γ Ω v τ' := by
  induction hrel generalizing Ω ρ τ' with
  | @lit _ _ _ lv hv hτ =>
      subst hv
      subst hτ
      cases hcp with
      | lit hsource htarget =>
          have htarget' : τ' = lv.toType :=
            htarget.trans hsource.symm
          exact ⟨.lit _, .lit rfl rfl, .lit rfl htarget',
            wf_consAnon_loanFree hwf rfl
              (by trivial) (by trivial)⟩
      | shrBorrow hsource htarget =>
          cases lv with
          | bool _ => simp [BC.Literal.Val.toType] at hsource
          | u32 _ => simp [BC.Literal.Val.toType] at hsource
          | i32 _ => simp [BC.Literal.Val.toType] at hsource
      | pair hsource htarget hleft hright =>
          cases lv with
          | bool _ => simp [BC.Literal.Val.toType] at hsource
          | u32 _ => simp [BC.Literal.Val.toType] at hsource
          | i32 _ => simp [BC.Literal.Val.toType] at hsource
      | shrLoan hsource hinner =>
          cases lv with
          | bool _ => simp [BC.Literal.Val.toType] at hsource
          | u32 _ => simp [BC.Literal.Val.toType] at hsource
          | i32 _ => simp [BC.Literal.Val.toType] at hsource
  | @pair _ _ _ v₁ v₂ τ₁ τ₂ hv hτ h₁ h₂ ih₁ ih₂ =>
      subst hv
      subst hτ
      cases hcp with
      | pair hsource htarget hcp₁ hcp₂ =>
          subst τ'
          injection hsource
          subst_vars
          have hread₁ := hread.append
            (Read.fieldFst rfl rfl (Read.base rfl rfl))
          have hread₂ := hread.append
            (Read.fieldSnd rfl rfl (Read.base rfl rfl))
          obtain ⟨v'₁, hcopy₁, hto₁, hwf₁⟩ :=
            ih₁ hwf hread₁ hal.1 halτ.1 hcp₁
          have hread₂' :
              EnvRead (Env.consAnon v'₁ Ω)
                ⟨ρ.pos + 1, ρ.projs ++ [.snd]⟩ v₂ :=
            (consAnon_envRead_succ (v := v'₁)).mpr hread₂
          obtain ⟨v'₂, hcopy₂, hto₂, hwf₂⟩ :=
            ih₂ hwf₁ hread₂' hal.2 halτ.2 hcp₂
          exact ⟨.pair v'₁ v'₂,
            .pair rfl rfl hcopy₁ hcopy₂,
            .pair rfl rfl hto₁ hto₂,
            wf_pair_of_stack hwf₂⟩
      | lit hsource htarget => simp at hsource
      | shrBorrow hsource htarget => simp at hsource
      | shrLoan hsource hinner => simp at hsource
  | @shrBorrow Γ' _ _ ℓ P α₀ τ₀ α β τ_b τ
      hv hτ hge hshared =>
      subst hv
      subst hτ
      cases hcp with
      | @shrBorrow _ _ δ τ hsource htarget =>
          subst τ'
          injection hsource
          subst_vars
          let copied :=
            Value.shrBorrow ℓ P δ τ (some δ) τ
          have hcopy : Copy Γ'
              (.shrBorrow ℓ P α₀ τ₀ α τ_b) copied :=
            .shrBorrow rfl rfl hshared hge
          have hwtCopied : copied.WellFormed Γ' :=
            ⟨.refl rfl, .refl rfl⟩
          have halCopied : copied.AllValidLifetimes Γ' :=
            ⟨by
                have h := halτ.1
                change BC.LftLive Γ' δ at h
                exact h,
              halτ.2,
              by
                have h := halτ.1
                change BC.LftLive Γ' δ at h
                exact h,
              halτ.2⟩
          obtain ⟨π_l, π', γ, v_l, v',
              hloan, hdisjoint, hα₀γ, hpe, hrel₀⟩ :=
            hwf.sbToSl hread
          have hrootLoan := hloan.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl))
          obtain ⟨ρ_out, hreadOut⟩ :=
            hpe.outputEnvRead hrootLoan
          have hrel' : SharedSubtypeVT Γ' v' τ :=
            SharedSubtypeVT.trans
              (hwf.wellFormed_of_envRead_current hreadOut)
              hrel₀ hshared
          exact ⟨copied, hcopy, .shrBorrow rfl rfl,
            wf_consAnon_shrBorrow_existing_current
              hwf hwtCopied halCopied
              ⟨π_l, π', γ, v_l, v', hloan,
                .trans hge hα₀γ,
                hpe.deref_mono hge, hrel'⟩⟩
      | lit hsource htarget => simp at hsource
      | pair hsource htarget hleft hright => simp at hsource
      | shrLoan hsource hinner => simp at hsource
  | @shrLoan _ _ _ ℓ α β v_inner τ
      hv hτ hge hinner ih =>
      subst hv
      subst hτ
      cases hcp with
      | shrLoan hsource hcpInner =>
          injection hsource
          subst_vars
          have hreadInner := hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl))
          obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
            ih hwf hreadInner hal.2 halτ.2 hcpInner
          exact ⟨target, .shrLoan rfl hcopy,
            htoTarget, hinvariant⟩
      | lit hsource htarget => simp at hsource
      | shrBorrow hsource htarget => simp at hsource
      | pair hsource htarget hleft hright => simp at hsource
  | deadMutBorrowSkip hv hinner ih =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        ih hwf
          (hread.append
            (Read.deadMutBorrow rfl rfl (Read.base rfl rfl)))
          hal.2.2.2 halτ hcp
      exact ⟨target, .deadMutBorrowSkip rfl hcopy,
        htoTarget, hinvariant⟩
  | deadShrBorrowSkip hv hinner ih =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        ih hwf
          (hread.append
            (Read.deadShrBorrow rfl rfl (Read.base rfl rfl)))
          hal.2.2 halτ hcp
      exact ⟨target, .deadShrBorrowSkip rfl hcopy,
        htoTarget, hinvariant⟩
  | botEnter hv hinner ih =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        ih hwf
          (hread.append
            (Read.bot rfl rfl (Read.base rfl rfl)))
          hal halτ hcp
      exact ⟨target, .botSkip rfl hcopy,
        htoTarget, hinvariant⟩
  | shrLoanLeft hv hinner ih =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        ih hwf
          (hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          hal.2 halτ hcp
      exact ⟨target, .shrLoan rfl hcopy,
        htoTarget, hinvariant⟩
  | virtualMutLoanSkip hv hinner ih =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        ih hwf
          (hread.append
            (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
          hal.2.2.1 halτ hcp
      exact ⟨target, .virtualMutLoanSkip rfl hcopy,
        htoTarget, hinvariant⟩
  | fakeMutLoanSkip hv hinner ih =>
      subst hv
      obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
        ih hwf
          (hread.append
            (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)))
          hal.2 halτ hcp
      exact ⟨target, .fakeMutLoanSkip rfl hcopy,
        htoTarget, hinvariant⟩
  | shrLoanDeadRight hτ hdead hinner ih =>
      subst hτ
      cases hcp with
      | shrLoan hsource hcpInner =>
          injection hsource
          subst_vars
          obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
            ih hwf hread hal halτ.2 hcpInner
          exact ⟨target, hcopy, htoTarget, hinvariant⟩
      | lit hsource htarget => simp at hsource
      | shrBorrow hsource htarget => simp at hsource
      | pair hsource htarget hleft hright => simp at hsource
  | shrBorrowDeadRight hτ hdead hcompat =>
      subst hτ
      cases hcp with
      | shrBorrow hsource htarget =>
          injection hsource
          subst_vars
          exact (hwf.lftWf.not_live_of_dead hdead
            (by
              have h := halτ.1
              change BC.LftLive _ _ at h
              exact h)).elim
      | lit hsource htarget => simp at hsource
      | pair hsource htarget hleft hright => simp at hsource
      | shrLoan hsource hinner => simp at hsource
  | deadShrBorrow hv hτ hge hshared =>
      subst hv
      subst hτ
      cases hcp with
      | shrBorrow hsource htarget =>
          injection hsource
          subst_vars
          have hwt := hwf.wellFormed_of_envRead_current hread
          have hnone :=
            hwt.deadShrBorrow_lifetime_eq_none hwf.lftWf hal
          subst hnone
          exact (hwf.lftWf.not_le_none
            (by
              have h := halτ.1
              change BC.LftLive _ _ at h
              exact h) hge).elim
      | lit hsource htarget => simp at hsource
      | pair hsource htarget hleft hright => simp at hsource
      | shrLoan hsource hinner => simp at hsource
  | mutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        UsableSharedLifetime.not_dead hwf.lftWf
          ⟨_, hal.1, hle⟩
      exact (BC.SharedSubtype.usableMutLoan_not_copy
        hwf.lftWf hnotDead hshared halτ hcp).elim
  | @virtualMutLoan Γ' _ _ α₀ α β v_inner
      τ_f τ_view τ_seq hv hle hmem hshared =>
      subst hv
      have hα₀live : BC.LftLive Γ' α₀ := by
        simpa [BC.LftLiveOpt] using hal.1
      have hnotDead : ¬ BC.LftDead _ _ :=
        UsableSharedLifetime.not_dead hwf.lftWf
          ⟨_, hα₀live, hle⟩
      exact (BC.SharedSubtype.usableMutLoan_not_copy
        hwf.lftWf hnotDead hshared halτ hcp).elim
  | mutBorrow hv hτ hge hcompat hinner
  | deadMutBorrow hv hτ hge hcompat hshared
  | fakeMutLoan hv hτ hle hinner
  | box hv hτ hinner
  | botBot hv hτ hcompat
  | bot hτ hcompat
  | mutLoanRight hτ hinner
  | mutBorrowDeadRight hτ hdead hcompat =>
      cases hcp with
      | lit _ _ => simp_all
      | shrBorrow _ _ => simp_all
      | pair _ _ _ _ => simp_all
      | shrLoan _ _ => simp_all

theorem opCopy_sim_held {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ τ' : BC.Value}
    {π : BC.Path}
    (hinv : Env.CoreSimInvariant Γ held Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcp : BC.Copy τ τ') :
    CoreOpSimHeld Γ held Ω (.copy p) τ' Ω.toBC := by
  obtain ⟨hwf, hanon⟩ := hinv
  have haccFull :
      BC.EnvAccess Γ (Env.consAnonList held Ω).toBC
        p .immut τ π := by
    simpa using hacc
  obtain ⟨v, π', ρ, hpl, hrel, hread, hal⟩ :=
    access_shared hwf haccFull
  obtain ⟨i, Pi⟩ := π
  have halτ : BC.Value.AllLive Γ τ :=
    access_toBC_allLive hwf haccFull
  obtain ⟨target, hcopy, htoTarget, hwfTarget⟩ :=
    Value.sharedCopy hwf hread hal hrel halτ hcp
  refine ⟨Ω, target,
    EvalOp.copy rfl hpl hcopy (.refl rfl) rfl,
    ?_, rfl, htoTarget⟩
  exact ⟨by
    simpa [Env.consAnonList] using hwfTarget, hanon⟩

theorem operand_core_sim_held {Γ : LftCtx} {Ω_r : BC.Env}
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp Γ Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.CoreSimInvariant Γ held Ω → Ω.toBC = Ω_r →
      CoreOpSimHeld Γ held Ω op τ Ω_r' := by
  induction hbc with
  | move hop hacc hmv hwr =>
      intro held Ω hinv hΩ
      subst hop
      rw [← hΩ] at hacc hwr
      exact opMove_sim_held hinv hacc hmv hwr
  | copy hop hacc hcp hΩ' =>
      intro held Ω hinv hΩ
      subst hop
      subst hΩ'
      rw [← hΩ] at hacc
      simpa [hΩ] using opCopy_sim_held hinv hacc hcp
  | lit hop hτ hΩ' =>
      intro held Ω hinv hΩ
      subst hop
      subst hτ
      subst hΩ'
      simpa [hΩ] using opLit_sim_held hinv
  | pair hop hτ he₁ he₂ ih₁ ih₂ =>
      intro held Ω hinv hΩ
      subst hop
      obtain ⟨Ω₁, v₁, he₁l, hinv₁, hΩ₁, hto₁⟩ :=
        ih₁ hinv hΩ
      obtain ⟨Ω₂, v₂, he₂l, hinv₂, hΩ₂, hto₂⟩ :=
        ih₂ hinv₁ hΩ₁
      obtain ⟨hwf₂, hanon₂⟩ := hinv₂
      refine ⟨Ω₂, .pair v₁ v₂, ?_, ?_, hΩ₂, ?_⟩
      · exact EvalOp.pair rfl rfl he₁l
          (by simpa [Env.consAnonList] using he₂l)
      · refine ⟨?_, hanon₂⟩
        simpa [Env.consAnonList] using wf_pair_of_stack hwf₂
      · subst hτ
        exact ToBC.pair rfl rfl hto₁ hto₂

theorem operand_core_sim {Γ : LftCtx} {Ω : Env}
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp Γ Ω.toBC op τ Ω_r')
    (hinv : Env.CoreSimInvariant Γ [] Ω) :
    CoreOpSim Γ Ω op τ Ω_r' := by
  simpa [CoreOpSimHeld, CoreOpSim, Env.consAnonList] using
    (operand_core_sim_held hbc hinv rfl)

theorem opLit_sim {Γ : LftCtx} {Ω : Env} {lv : Literal}
    (hinv : Env.CoreSimInvariant Γ [] Ω) :
    CoreOpSim Γ Ω (.lit lv) lv.toType Ω.toBC := by
  simpa [CoreOpSimHeld, CoreOpSim, Env.consAnonList] using
    (opLit_sim_held (held := []) hinv)

theorem opMove_sim {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {π : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.CoreSimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ π)
    (hmv : τ.isMoveable = true)
    (hwr : BC.EnvWrite Ω.toBC π (.bot τ) Ω_r') :
    CoreOpSim Γ Ω (.move p) τ Ω_r' := by
  simpa [CoreOpSimHeld, CoreOpSim, Env.consAnonList] using
    (opMove_sim_held (held := []) hinv hacc hmv hwr)

theorem opCopy_sim {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ τ' : BC.Value} {π : BC.Path}
    (hinv : Env.CoreSimInvariant Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcp : BC.Copy τ τ') :
    CoreOpSim Γ Ω (.copy p) τ' Ω.toBC := by
  simpa [CoreOpSimHeld, CoreOpSim, Env.consAnonList] using
    (opCopy_sim_held (held := []) hinv hacc hcp)

end BorrowCheck.LLBCA
