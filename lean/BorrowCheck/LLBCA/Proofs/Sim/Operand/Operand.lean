import BorrowCheck.LLBCA.Proofs.Sim.Contracts
import BorrowCheck.LLBCA.Proofs.Sim.Access
import BorrowCheck.LLBCA.Proofs.Sim.Write
import BorrowCheck.LLBCA.Proofs.Sim.MoveReloc
import BorrowCheck.LLBCA.Proofs.Sim.Moveable
import BorrowCheck.LLBCA.Proofs.Sim.Operand.Held
import BorrowCheck.LLBCA.Proofs.Sim.Operand.TupleWf
import BorrowCheck.LLBCA.Proofs.Sim.Operand.ConsWf
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess
import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem List.mem_of_mem_set_named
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

theorem Env.AnonDroppable.write_place {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v nv : Value} {π : BC.Path}
    (hdrop : Env.AnonDroppable D Δ Γ Ω)
    (hpl : Place Γ Ω p .mut v π)
    (hwr : EnvWrite Ω π nv Ω') :
    Env.AnonDroppable D Δ Γ Ω' := by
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

theorem opLit_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {lv : Literal}
    (hinv : Env.CoreSimInvariant D Δ Γ held Ω) :
    CoreOpSimHeld D Δ Γ held Ω (.lit lv) lv.toType Ω.toBC := by
  obtain ⟨hwf, hanon⟩ := hinv
  refine ⟨Ω, .lit lv, EvalOp.lit rfl rfl rfl, ?_, rfl,
    ToBC.lit rfl rfl⟩
  refine ⟨?_, hanon⟩
  simpa [Env.consAnonList] using
    wf_consAnon_loanFree hwf rfl (by trivial) (by trivial)

theorem opMove_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ : BC.Value}
    {π : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.CoreSimInvariant D Δ Γ held Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ π)
    (hmv : τ.isMoveable D Δ.toBC)
    (hwr : BC.EnvWrite Ω.toBC π (.bot τ) Ω_r') :
    CoreOpSimHeld D Δ Γ held Ω (.move p) τ Ω_r' := by
  obtain ⟨hwf, hanon⟩ := hinv
  obtain ⟨i_r, Pi⟩ := π
  obtain ⟨v, i_l, hpl_base, hto, hal, hup⟩ :=
    access_toBC_mut_held hwf hacc
  have hpl := place_mut_lift (held := held) hpl_base
  have hmv_v : v.isMoveable Δ :=
    toBC_isMoveable hwf.declsWf hwf.lftWf hwf.tyVarsMove
      (place_wellFormed hwf.bindingsWf hpl) hal hto hmv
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
      (fun q hq => Value.WellFormed.consIndexed _ (hwf.bindingsWf q hq))
  refine ⟨Ω', v,
    EvalOp.move rfl hpl hmv_v hto (.refl rfl) hwl, ?_, ?_, hto⟩
  · exact ⟨wf_move_relocate hwf hpl hto hwl
      (Env.UnfoldedPath.consAnonList (held := held) hup) hacc.bot_not_mem,
      hanon.write_place hpl_base hwl_base⟩
  · simpa using hto_env

private theorem consAnon_shrBorrow_read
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

theorem wf_consAnon_shrBorrow_existing {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hwt : Value.WellFormed D Δ Γ
      (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hal : Value.AllValidLifetimes Γ
      (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hmatch : ∃ (π_l π' : BC.Path) (β : Option Lifetime)
      (v_l v' : Value),
      EnvRead Ω π_l (.shrLoan ℓ β v_l) ∧
      BC.LftLe Γ (some α₀) β ∧
      PlaceEval Γ Ω (π_l ++ [BC.PathElem.loan])
        v_l P (.deref α₀) v' π' ∧
      SharedSubtypeVT D Δ Γ v' τ₀) :
    Env.WellFormedAndLive D Δ Γ
      (Env.consAnon (.shrBorrow ℓ P α₀ τ₀ α τ) Ω) := by
  let head := Value.shrBorrow ℓ P α₀ τ₀ α τ
  refine {
    lftWf := hwf.lftWf
    declsWf := hwf.declsWf
    tyVarsConcrete := hwf.tyVarsConcrete
    tyVarsFrozen := hwf.tyVarsFrozen
    tyVarsCopy := hwf.tyVarsCopy
    tyVarsMove := hwf.tyVarsMove
    tyVarsForget := hwf.tyVarsForget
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
    rcases consAnon_shrBorrow_read hread with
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
    rcases consAnon_shrBorrow_read hread with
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
    rcases consAnon_shrBorrow_read hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · cases hzero.2 <;> simp_all
    · rcases consAnon_shrBorrow_read hread' with
        hzero' | ⟨ρ', hpath', hsource'⟩
      · cases hzero'.2 <;> simp_all
      · subst π
        subst π'
        have heq := hwf.mlUnique hsource hsource'
        subst ρ'
        rfl
  · intro π π' k α₀ α'₀ α α' τ_p τ'_p v v'
      hread hread'
    rcases consAnon_shrBorrow_read hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · cases hzero.2 <;> simp_all
    · rcases consAnon_shrBorrow_read hread' with
        hzero' | ⟨ρ', hpath', hsource'⟩
      · cases hzero'.2 <;> simp_all
      · subst π
        subst π'
        have heq := hwf.mbUnique hsource hsource'
        subst ρ'
        rfl
  · intro π π' k β β' v v' hread hread'
    rcases consAnon_shrBorrow_read hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · cases hzero.2 <;> simp_all
    · rcases consAnon_shrBorrow_read hread' with
        hzero' | ⟨ρ', hpath', hsource'⟩
      · cases hzero'.2 <;> simp_all
      · subst π
        subst π'
        have heq := hwf.slUnique hsource hsource'
        subst ρ'
        rfl
  · intro π_b k Q β₀ σ₀ β σ hread
    rcases consAnon_shrBorrow_read hread with
      hzero | ⟨ρ, hpath, hsource⟩
    · cases hzero.2 with
      | base hQ hvalue =>
          injection hvalue with hk hQ hβ₀ hσ₀ hβ hσ
          subst_vars
          obtain ⟨π_l, π', γ, v_l, v',
              hloan, hle, hpe, hshared⟩ := hmatch
          have hpe' := hpe.consAnon
            (v₀ := Value.shrBorrow k Q β₀ σ₀ β σ)
          exact ⟨⟨π_l.pos + 1, π_l.projs⟩,
            shiftPath π', γ, v_l, v',
            (consAnon_envRead_succ
              (v := Value.shrBorrow k Q β₀ σ₀ β σ)).mpr hloan,
            hle, by
              change PlaceEval Γ
                (Env.consAnon
                  (Value.shrBorrow k Q β₀ σ₀ β σ) Ω)
                ⟨π_l.pos + 1,
                  π_l.projs ++ [BC.PathElem.loan]⟩
                v_l Q (.deref β₀) v' (shiftPath π')
              simpa [shiftPath] using hpe',
            hshared⟩
      | var hv _ _ => simp at hv
      | derefBox hv _ _ => simp at hv
      | derefMutBorrow hv _ _ => simp at hv
      | deadMutBorrow hv _ _ => simp at hv
      | deadShrBorrow hv _ _ => simp at hv
      | virtualMutLoan hv _ _ => simp at hv
      | fakeMutLoan hv _ _ => simp at hv
      | bot hv _ _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | fieldTuple hv _ _ _ => simp at hv
      | fieldAdt hv _ _ _ => simp at hv
    · subst π_b
      obtain ⟨π_l, π', γ, v_l, v',
          hloan, hle, hpe, hshared⟩ :=
        hwf.sbToSl hsource
      exact ⟨⟨π_l.pos + 1, π_l.projs⟩,
        shiftPath π', γ, v_l, v',
        (consAnon_envRead_succ (v := head)).mpr hloan,
        hle,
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
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (source : Value)
    (targetTy : BC.Value) : Prop :=
  ∃ target : Value,
    Copy Δ Γ source target ∧
    ToBC target targetTy ∧
    Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω)

def Value.ExactCopyFrozenResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (source : Value)
    (targetTy : BC.Value) : Prop :=
  ∃ target : Value,
    Copy Δ Γ source target ∧
    ToBC target targetTy ∧
    (source.Frozen Γ → target.Frozen Γ) ∧
    Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω)

private theorem Values.Frozen.get
    {Γ : LftCtx} {vs : List Value}
    (h : Values.Frozen Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].Frozen Γ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private theorem Values.Frozen.of_get
    {Γ : LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].Frozen Γ) :
    Values.Frozen Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        have hs := h (i + 1) (by simpa using Nat.succ_lt_succ hi)
        rw [List.getElem_cons_succ] at hs
        exact hs)⟩

private theorem latestFuture_allFrozenDeep
    {Γ : LftCtx} {τ_f : BC.Value} {τs : List BC.Value}
    (hbase : BCValueAllFrozenDeep Γ τ_f)
    (hrest : ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact hbase
  | cons τ τs ih =>
      exact ih (hrest τ (by simp))
        (fun τ' hmem => hrest τ' (by simp [hmem]))

private theorem BC.Copyable.copyResult {Δ : TyVarCtx}
    {Γ : LftCtx} {τ : BC.Value}
    (hcopy : BC.Copyable BC.TyVarCtx.empty τ) :
    ∃ τ', BC.Copy Δ.toBC τ τ' ∧
      BC.Subtype D Δ.toBC Γ τ' τ := by
  induction hcopy with
  | lit hτ =>
      subst_vars
      exact ⟨_, .lit rfl rfl, .refl rfl⟩
  | var hτ hconstraint =>
      subst_vars
      exact (hconstraint.elim)
  | shrBorrow hτ =>
      subst_vars
      exact ⟨_, .shrBorrow rfl rfl, .refl rfl⟩
  | tuple hτ hcomponents ih =>
      subst_vars
      rename_i τs
      classical
      let τs' : List BC.Value :=
        List.ofFn (fun i : Fin τs.length =>
          (ih i.val i.isLt).choose)
      have hlen : τs.length = τs'.length := by
        simp [τs']
      exact ⟨.tuple τs',
        .tuple rfl rfl hlen (fun i hi => by
          simpa [τs'] using (ih i hi).choose_spec.1),
        .tuple rfl rfl hlen.symm (fun i hi => by
          have hiSource : i < τs.length := by omega
          simpa [τs'] using (ih i hiSource).choose_spec.2)⟩
  | shrLoan hτ hinner ih =>
      subst_vars
      obtain ⟨τ', hcopy, hsub⟩ := ih
      exact ⟨τ', .shrLoan rfl hcopy,
        .shrLoanRight rfl rfl hsub⟩

private theorem BC.Copyable.of_subtype {Δ : TyVarCtx}
    {Γ : LftCtx} (hΓ : LftCtxWellFormed Γ)
    {source target : BC.Value}
    (hsourceFrozen : BCValueAllFrozenDeep Γ source)
    (htargetFrozen : target.AllFrozen Γ)
    (hsub : BC.Subtype D Δ.toBC Γ source target)
    (hcopy : BC.Copyable BC.TyVarCtx.empty target) :
    BC.Copyable BC.TyVarCtx.empty source := by
  revert hsourceFrozen htargetFrozen hcopy
  apply BC.Subtype.rec (t := hsub)
    (motive_1 := fun ctx source target _ =>
      LftCtxWellFormed ctx →
      BCValueAllFrozenDeep ctx source →
      target.AllFrozen ctx →
      BC.Copyable BC.TyVarCtx.empty target →
      BC.Copyable BC.TyVarCtx.empty source)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ => True)
  case refl =>
    intro ctx source target heq hΓ hsourceFrozen htargetFrozen hcopy
    subst target
    exact hcopy
  case mutBorrow =>
    intros
    subst_vars
    exact nomatch (by assumption :
      BC.Copyable BC.TyVarCtx.empty (.mutBorrow _ _ _))
  case shrBorrow =>
    intro ctx source target α β τ τ' hsource htarget hle
      hinner hΓ hsourceFrozen htargetFrozen hcopy
    subst source
    subst target
    simp only [BCValueAllFrozenDeep] at hsourceFrozen
    simp only [BC.Value.AllFrozen] at htargetFrozen
    cases hcopy with
    | lit htarget => simp at htarget
    | var htarget hconstraint => simp at htarget
    | shrBorrow htarget =>
        cases α with
        | none => exact hsourceFrozen.1.elim
        | some α => exact .shrBorrow rfl
    | tuple htarget hcomponents => simp at htarget
    | shrLoan htarget hinner => simp at htarget
  case mutLoan =>
    intros
    subst_vars
    exact nomatch (by assumption :
      BC.Copyable BC.TyVarCtx.empty (.mutLoan _ _))
  case shrLoan =>
    intro ctx source target α β τ τ' hsource htarget hle
      hinner ih hΓ hsourceFrozen htargetFrozen hcopy
    subst source
    subst target
    simp only [BCValueAllFrozenDeep] at hsourceFrozen
    simp only [BC.Value.AllFrozen] at htargetFrozen
    cases hcopy with
    | lit htarget => simp at htarget
    | var htarget hconstraint => simp at htarget
    | shrBorrow htarget => simp at htarget
    | tuple htarget hcomponents => simp at htarget
    | shrLoan htarget hcopyInner =>
        injection htarget
        subst_vars
        exact .shrLoan rfl
          (ih hΓ hsourceFrozen.2 htargetFrozen.2 hcopyInner)
  case box =>
    intros
    subst_vars
    exact nomatch (by assumption :
      BC.Copyable BC.TyVarCtx.empty (.box _))
  case tuple =>
    intro ctx source target τs τs' hsource htarget hlen
      hcomponents ih hΓ hsourceFrozen htargetFrozen hcopy
    subst source
    subst target
    simp only [BCValueAllFrozenDeep] at hsourceFrozen
    simp only [BC.Value.AllFrozen] at htargetFrozen
    cases hcopy with
    | lit htarget => simp at htarget
    | var htarget hconstraint => simp at htarget
    | shrBorrow htarget => simp at htarget
    | tuple htarget hcopyComponents =>
        rename_i copyTs
        injection htarget with hEq
        subst copyTs
        exact .tuple rfl (fun i hi =>
          ih i hi hΓ
            (hsourceFrozen τs[i] (List.getElem_mem hi))
            (htargetFrozen τs'[i]
              (List.getElem_mem (by
                rw [← hlen]
                exact hi)))
            (hcopyComponents i (by omega)))
    | shrLoan htarget hinner => simp at htarget
  case bot =>
    intros
    subst_vars
    exact nomatch (by assumption :
      BC.Copyable BC.TyVarCtx.empty (.bot _))
  case mutBorrowDeadRight =>
    intros
    subst_vars
    exact nomatch (by assumption :
      BC.Copyable BC.TyVarCtx.empty (.mutBorrow _ _ _))
  case shrBorrowDeadRight =>
    intro ctx source target α τ htarget hdead hforget
      hcompat ihForget hΓ hsourceFrozen htargetFrozen hcopy
    subst target
    simp only [BC.Value.AllFrozen] at htargetFrozen
    cases α with
    | none => exact htargetFrozen.1.elim
    | some α =>
        exact (hΓ.not_live_of_dead hdead
          (hΓ.1 htargetFrozen.1)).elim
  case mutLoanDeadLeft =>
    intro ctx source target α τ τ' hsource htarget hdead
      hinner ih hΓ hsourceFrozen htargetFrozen hcopy
    subst source
    simp only [BCValueAllFrozenDeep] at hsourceFrozen
    cases α with
    | none => exact hsourceFrozen.1.elim
    | some α =>
        exact (hΓ.not_live_of_dead hdead
          (hΓ.1 hsourceFrozen.1)).elim
  case shrLoanDeadLeft =>
    intro ctx source target α τ τ' hsource htarget hdead
      hinner ih hΓ hsourceFrozen htargetFrozen hcopy
    subst source
    simp only [BCValueAllFrozenDeep] at hsourceFrozen
    cases α with
    | none => exact hsourceFrozen.1.elim
    | some α =>
        exact (hΓ.not_live_of_dead hdead
          (hΓ.1 hsourceFrozen.1)).elim
  case mutLoanRight =>
    intros
    subst_vars
    exact nomatch (by assumption :
      BC.Copyable BC.TyVarCtx.empty (.mutLoan _ _))
  case mutLoanSame =>
    intros
    subst_vars
    exact nomatch (by assumption :
      BC.Copyable BC.TyVarCtx.empty (.mutLoan _ _))
  case shrLoanRight =>
    intro ctx source target α τ τ' hsource htarget hinner ih
      hΓ hsourceFrozen htargetFrozen hcopy
    subst source
    subst target
    simp only [BC.Value.AllFrozen] at htargetFrozen
    cases hcopy with
    | lit htarget => simp at htarget
    | var htarget hconstraint => simp at htarget
    | shrBorrow htarget => simp at htarget
    | tuple htarget hcomponents => simp at htarget
    | shrLoan htarget hcopyInner =>
        injection htarget
        subst_vars
        exact ih hΓ hsourceFrozen htargetFrozen.2 hcopyInner
  case var => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case mutBorrowEndable => intros; trivial
  case lit => intros; trivial
  case mutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case struct => intros; trivial
  case bot => intros; trivial
  case adt | cons | consAdt | adtStruct =>
    -- The target of these rules is a folded ADT or a constructor application,
    -- neither of which `BC.Copyable` can derive.
    intros
    rename_i hcopy
    subst_vars
    cases hcopy <;> simp_all
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case adt => intros; trivial
  case cons => intros; trivial
  case a => exact hΓ

private theorem ToBC.frozenDeep
    {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (hto : ToBC v τ) (hfrozen : v.Frozen Γ) :
    BCValueAllFrozenDeep Γ τ := by
  induction hto with
  | lit hv hτ =>
      subst hv
      subst hτ
      rename_i lv
      cases lv with
      | bool _ =>
          simp [BCValueAllFrozenDeep, BC.Literal.Val.toType,
            BC.Literal.Val.ty]
      | u32 _ =>
          simp [BCValueAllFrozenDeep, BC.Literal.Val.toType,
            BC.Literal.Val.ty]
      | i32 _ =>
          simp [BCValueAllFrozenDeep, BC.Literal.Val.toType,
            BC.Literal.Val.ty]
  | var hv hτ =>
      subst hv
      subst hτ
      simp only [BCValueAllFrozenDeep]
  | tuple hv hτ hlen hcomponents ih =>
      subst_vars
      simp only [BCValueAllFrozenDeep]
      intro τ hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact ih i (by omega) (Values.Frozen.get hfrozen i (by omega))
  | mutLoan hv hτ =>
      subst_vars
      simp only [BCValueAllFrozenDeep]
      exact ⟨hfrozen.2.1,
        latestFuture_allFrozenDeep hfrozen.2.2.1
          hfrozen.2.2.2⟩
  | mutBorrow hv hto hτ ih =>
      subst_vars
      simp only [BCValueAllFrozenDeep]
      exact ⟨hfrozen.2.1, hfrozen.2.2.1, ih hfrozen.2.2.2⟩
  | deadMutBorrow hv hτ =>
      subst_vars
      rename_i inner
      cases inner with
      | none =>
          simp only [BCValueAllFrozenDeep]
          exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2⟩
      | some inner =>
          simp only [BCValueAllFrozenDeep]
          exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.1⟩
  | virtualMutLoan hv hτ =>
      subst_vars
      simp only [BCValueAllFrozenDeep]
      exact ⟨hfrozen.2.1,
        latestFuture_allFrozenDeep hfrozen.2.2.2.1
          hfrozen.2.2.2.2⟩
  | fakeMutLoan hv hto hτ ih =>
      subst_vars
      simp only [BCValueAllFrozenDeep]
      exact ⟨hfrozen.1, ih hfrozen.2⟩
  | shrLoan hv hto hτ ih =>
      subst_vars
      simp only [BCValueAllFrozenDeep]
      exact ⟨hfrozen.1, ih hfrozen.2⟩
  | shrBorrow hv hτ =>
      subst_vars
      simp only [BCValueAllFrozenDeep]
      exact ⟨hfrozen.2.2.1, hfrozen.2.2.2⟩
  | deadShrBorrow hv hτ =>
      subst_vars
      rename_i inner
      cases inner with
      | none =>
          simp only [BCValueAllFrozenDeep]
          exact ⟨hfrozen.1, hfrozen.2⟩
      | some inner =>
          simp only [BCValueAllFrozenDeep]
          exact ⟨hfrozen.1, hfrozen.2.1⟩
  | box hv hto hτ ih =>
      subst_vars
      simp only [BCValueAllFrozenDeep]
      exact ih hfrozen
  | bot hv hτ =>
      subst_vars
      simp only [BCValueAllFrozenDeep]
  | adt hv hτ =>
      subst_vars
      simp only [Value.Frozen] at hfrozen
      simp only [BCValueAllFrozenDeep]
      exact ⟨hfrozen.2.2.1, hfrozen.2.2.2.1⟩
  | cons hv hlen hcomponents hτ ih =>
      subst_vars
      simp only [Value.Frozen] at hfrozen
      simp only [BCValueAllFrozenDeep]
      refine ⟨hfrozen.2.2.1, hfrozen.2.2.2.1, ?_⟩
      intro υ hmem
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact ih k (by omega) (Values.Frozen.get hfrozen.2.2.2.2 k (by omega))

theorem Value.exactCopy (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {ρ : BC.Path}
    {v : Value} {τ τ' : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hread : EnvRead Ω ρ v)
    (hto : ToBC v τ)
    (hcp : BC.Copy Δ.toBC τ τ')
    (rank : Nat) (hrank : sizeOf v < rank) :
    Value.ExactCopyFrozenResult D Δ Γ Ω v τ' := by
  induction hcp generalizing Ω ρ v with
  | lit hτ hτ' =>
      subst hτ
      subst hτ'
      cases hto with
      | var _ htype => simp at htype
      | lit hv htype =>
          subst hv
          injection htype with hlit
          subst hlit
          exact ⟨.lit _, .lit rfl rfl, .lit rfl rfl,
            fun hfrozen => hfrozen,
            wf_consAnon_loanFree hwf rfl
              (by trivial) (by trivial)⟩
      | tuple _ htype _ _ => simp at htype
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
      | adt =>
          simp_all
      | cons =>
          simp_all
  | var hτ hτ' hconstraint =>
      rename_i vSource vTarget name
      subst_vars
      cases hto with
      | var hv hresult =>
          rename_i innerName inner
          injection hresult with hname
          subst innerName
          have hsourceEq := hv
          rw [hsourceEq] at hread
          have hwrapWf :=
            hwf.wellFormed_of_envRead hread
          obtain ⟨τ_c, hlookup, hwfInner, htype,
              hfrozen, hwfτc⟩ := hwrapWf
          obtain ⟨τ_v, htoInner, hsub⟩ := htype
          obtain ⟨τ_c', hlookup', hcopyable⟩ :=
            hwf.tyVarsCopy hconstraint
          have hτc : τ_c' = τ_c :=
            Option.some.inj (hlookup'.symm.trans hlookup)
          subst τ_c'
          have hsourceFrozen :=
            ToBC.frozenDeep htoInner hfrozen
          have hcopyableSource :=
            BC.Copyable.of_subtype hwf.lftWf hsourceFrozen
              (hwf.tyVarsFrozen hlookup) hsub hcopyable
          obtain ⟨τ_v', hcopyBC, hback⟩ :=
            BC.Copyable.copyResult (Γ := Γ) hcopyableSource
          have hreadInner := hread.append
            (Read.var rfl rfl (Read.base rfl rfl))
          have hdecrease :
              sizeOf inner < sizeOf (Value.var name inner) := by
            simp only [Value.var.sizeOf_spec]
            omega
          have hrankDecrease : sizeOf inner + 1 < rank := by
            have hsourceSize :
                sizeOf (Value.var name inner) = sizeOf v :=
              congrArg sizeOf hsourceEq.symm
            have hbound :
                sizeOf inner + 1 ≤
                  sizeOf (Value.var name inner) := by
              simp only [Value.var.sizeOf_spec]
              omega
            omega
          obtain ⟨targetInner, hcopyInner, htoTarget,
              htargetFrozen, htargetInv⟩ :=
            Value.exactCopy hD hwf hreadInner htoInner hcopyBC
              (sizeOf inner + 1) (Nat.lt_succ_self _)
          have htargetInnerWf :=
            htargetInv.wellFormed_of_envRead
              (EnvRead.base (π := ⟨0, []⟩)
                (consAnon_lookup_zero _ _)
                (Read.base rfl rfl))
          have htargetType : HasType D Δ Γ targetInner τ_c :=
            ⟨τ_v', htoTarget, BC.Subtype.trans hD
              (htoTarget.toBC_eq ▸ htargetInnerWf.toBC) hback hsub⟩
          have htargetForget : ∀ inside : Bool, TyVarForget Δ name inside →
              Forgettable D Δ Γ inside targetInner := by
            intro inside hinside
            have hbcSrc := (hwfτc.2 inside hinside).toBC
            rw [htoInner.toBC_eq] at hbcSrc
            exact Forgettable.of_toBC hD htargetInnerWf htoTarget
              (BC.Subtype.forgettable_left hD
                (htoTarget.toBC_eq ▸ htargetInnerWf.toBC) hback hbcSrc)
          have htargetWf :
              (Value.var name targetInner).WellFormed D Δ Γ :=
            ⟨τ_c, hlookup, htargetInnerWf,
              htargetType, htargetFrozen hfrozen, hwfτc.1, htargetForget⟩
          exact ⟨.var name targetInner,
            .var hsourceEq rfl hconstraint hcopyInner,
            .var rfl rfl,
            fun hsource => by
              rw [hsourceEq] at hsource
              simp only [Value.Frozen] at hsource ⊢
              exact htargetFrozen hsource,
            wf_consAnon_var htargetWf htargetInv⟩
      | lit hv hresult => cases hresult
      | tuple hv hresult hlen hcomponents => cases hresult
      | mutLoan hv hresult => cases hresult
      | mutBorrow hv hinner hresult => cases hresult
      | deadMutBorrow hv hresult => cases hresult
      | virtualMutLoan hv hresult => cases hresult
      | fakeMutLoan hv hinner hresult => cases hresult
      | shrLoan hv hinner hresult => cases hresult
      | shrBorrow hv hresult => cases hresult
      | deadShrBorrow hv hresult => cases hresult
      | box hv hinner hresult => cases hresult
      | bot hv hresult => cases hresult
      | adt =>
          simp_all
      | cons =>
          simp_all
  | @shrBorrow source target α τ hsource htarget =>
      subst source
      subst target
      rcases toBC_shrBorrow_inv hto with
        ⟨ℓ, P, α₀, τ₀, hvalue⟩ |
        ⟨v_inner, hvalue⟩
      · rw [hvalue] at hread
        have hwt := hwf.wellFormed_of_envRead hread
        have hal := hwf.allLive_of_envRead hread
        obtain ⟨π_l, π', β, v_l, v',
            hloan, hle, hpe, hshared⟩ :=
          hwf.sbToSl hread
        let copied :=
          Value.shrBorrow ℓ P α τ (some α) τ
        have hcopy : Copy Δ Γ
            v copied :=
          .shrBorrow hvalue rfl hwt.2.1 hwt.1
        have hwtCopied : copied.WellFormed D Δ Γ :=
          ⟨.refl rfl, .refl rfl, hwt.2.2.2, hwt.2.2.2⟩
        have halCopied : copied.AllValidLifetimes Γ :=
          ⟨hal.2.2.1, hal.2.2.2,
            by simpa using hal.2.2.1, hal.2.2.2⟩
        have hrootLoan := hloan.append
          (Read.shrLoan rfl rfl (Read.base rfl rfl))
        obtain ⟨ρ_out, hreadOut⟩ :=
          hpe.outputEnvRead hrootLoan
        have hwfOut :=
          hwf.wellFormed_of_envRead hreadOut
        have hsharedCopied : SharedSubtypeVT D Δ Γ v' τ :=
          SharedSubtypeVT.trans hwf.declsWf hwfOut hshared hwt.2.1
        exact ⟨copied, hcopy, .shrBorrow rfl rfl,
            fun hfrozen => by
              rw [hvalue] at hfrozen
              simp only [Value.Frozen] at hfrozen ⊢
              exact ⟨hfrozen.2.2.1, hfrozen.2.2.2,
                hfrozen.2.2.1, hfrozen.2.2.2⟩,
            wf_consAnon_shrBorrow_existing
              hwf hwtCopied halCopied
              ⟨π_l, π', β, v_l, v', hloan,
                .trans hwt.1 hle,
                hpe.deref_mono hwt.1,
                hsharedCopied⟩⟩
      · rw [hvalue] at hread
        have hwt := hwf.wellFormed_of_envRead hread
        have hal := hwf.allLive_of_envRead hread
        have hnone :=
          hwt.deadShrBorrow_lifetime_eq_none
            hwf.lftWf hal
        simp at hnone
  | tuple hsource htarget hlen hcopies ih =>
      subst hsource
      subst htarget
      obtain ⟨vs, hvalue, hlenTo, htos⟩ :=
        toBC_tuple_inv hto
      rw [hvalue] at hread
      rename_i τs τs'
      classical
      have build : ∀ i, (hi : i ≤ vs.length) →
          ∃ outs : List Value,
            outs.length = i ∧
            (∀ j (hj : j < i) (hjOut : j < outs.length),
              Copy Δ Γ (vs.get ⟨j, by omega⟩)
                (outs.get ⟨j, hjOut⟩)) ∧
            (∀ j (hj : j < i) (hjOut : j < outs.length),
              ToBC (outs.get ⟨j, hjOut⟩)
                (τs'.get ⟨j, by omega⟩)) ∧
            (∀ j (hj : j < i) (hjOut : j < outs.length),
              vs[j].Frozen Γ →
                (outs.get ⟨j, hjOut⟩).Frozen Γ) ∧
            Env.WellFormedAndLive D Δ Γ
              (Env.consAnonList outs.reverse Ω) := by
        intro i hi
        induction i with
        | zero =>
            exact ⟨[], rfl, (fun _ hj _ => by omega),
              (fun _ hj _ => by omega),
              (fun _ hj _ _ => by omega), by simpa using hwf⟩
        | succ i ihi =>
            have hiVs : i < vs.length := by omega
            have hiTarget : i < τs'.length := by omega
            obtain ⟨outs, hlenOut, hcopyOut, htoOut,
                hfrozenOut, hwfOut⟩ :=
              ihi (by omega)
            have hreadComp : EnvRead Ω
                ⟨ρ.pos, ρ.projs ++ [.field i]⟩ vs[i] :=
              hread.append
                (Read.fieldTuple rfl
                  (List.getElem?_eq_getElem hiVs) rfl
                  (Read.base rfl rfl))
            have hreadHeld : EnvRead
                (Env.consAnonList outs.reverse Ω)
                ⟨outs.length + ρ.pos,
                  ρ.projs ++ [.field i]⟩ vs[i] := by
              simpa only [List.length_reverse] using
                (consAnonList_envRead_shift
                (held := outs.reverse) (Ω := Ω)
                (k := ρ.pos) (P := ρ.projs ++ [.field i])
                (r := vs[i])).2 hreadComp
            obtain ⟨out, hcopyOne, htoOne,
                hfrozenOne, hwfOne⟩ :=
              ih i (by omega) hwfOut hreadHeld
                (htos i hiVs (by omega))
                (by
                  have hchild := Value.getElem_size_lt vs i hiVs
                  have hvRank :
                      sizeOf (Value.tuple vs) < rank := by
                    rw [← hvalue]
                    exact hrank
                  exact lt_trans hchild hvRank)
            refine ⟨outs ++ [out], by simp [hlenOut],
              ?_, ?_, ?_, ?_⟩
            · intro j hj hjOut
              by_cases hji : j < i
              · convert hcopyOut j hji (by omega) using 1
                simp only [List.get_eq_getElem]
                exact List.getElem_append_left (by omega)
              · have hjiEq : j = i := by omega
                subst j
                simpa [hlenOut] using hcopyOne
            · intro j hj hjOut
              by_cases hji : j < i
              · convert htoOut j hji (by omega) using 1
                simp only [List.get_eq_getElem]
                exact List.getElem_append_left (by omega)
              · have hjiEq : j = i := by omega
                subst j
                simpa [hlenOut] using htoOne
            · intro j hj hjOut hfrozen
              by_cases hji : j < i
              · convert hfrozenOut j hji (by omega) hfrozen using 1
                simp only [List.get_eq_getElem]
                exact List.getElem_append_left (by omega)
              · have hjiEq : j = i := by omega
                subst j
                simpa [hlenOut] using hfrozenOne hfrozen
            · simpa [List.reverse_append, Env.consAnonList] using hwfOne
      obtain ⟨outs, hlenOut, hcopyOut, htoOut,
          hfrozenOut, hwfOut⟩ :=
        build vs.length (by omega)
      exact ⟨.tuple outs,
        .tuple hvalue rfl hlenOut.symm
          (fun i hi => hcopyOut i hi (by omega)),
        .tuple rfl rfl (by omega)
          (fun i hi => htoOut i (by omega) hi),
        fun hfrozen => by
          rw [hvalue] at hfrozen
          simp only [Value.Frozen] at hfrozen ⊢
          exact Values.Frozen.of_get (fun i hi => by
            have hiSource : i < vs.length := by omega
            exact hfrozenOut i hiSource hi
              (Values.Frozen.get hfrozen i hiSource)),
        wf_tuple_of_stack hwfOut⟩
  | shrLoan hsource hinner ih =>
      subst hsource
      obtain ⟨ℓ, v_inner, hvalue, htoInner⟩ :=
        toBC_shrLoan_inv hto
      rw [hvalue] at hread
      have hreadInner := hread.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨target, hcopy, htoTarget,
          htargetFrozen, hinvariant⟩ :=
        ih hwf hreadInner htoInner
          (by
            have hbound :
                sizeOf v_inner < sizeOf v := by
              rw [hvalue]
              simp only [Value.shrLoan.sizeOf_spec]
              omega
            omega)
      exact ⟨target, .shrLoan hvalue hcopy,
        htoTarget, (fun hfrozen => by
          rw [hvalue] at hfrozen
          exact htargetFrozen hfrozen.2), hinvariant⟩
termination_by rank
decreasing_by
  exact hrankDecrease

private theorem BC.SharedSubtype.usableMutLoan_not_copy {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Option Lifetime} {τ σ σ' : BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hnotDead : ¬ BC.LftDead Γ α)
    (hsub : BC.SharedSubtype D Δ.toBC Γ (.mutLoan α τ) σ)
    (hal : BC.Value.AllLive Γ σ)
    (hcp : BC.Copy Δ.toBC σ σ') :
    False := by
  cases hsub with
  | mutLoanDeadLeft hsource htarget hdead hinner =>
      injection hsource
      subst_vars
      exact hnotDead hdead
  | shrLoanRight hsource htarget hinner =>
      cases hcp with
      | var hsource htarget hconstraint => simp_all
      | shrLoan hcopySource hcopyInner =>
          injection htarget.symm.trans hcopySource
          subst_vars
          exact BC.SharedSubtype.usableMutLoan_not_copy
            hΓ hnotDead hinner hal.2 hcopyInner
      | lit hcopySource hcopyTarget => simp_all
      | shrBorrow hcopySource hcopyTarget => simp_all
      | tuple hcopySource hcopyTarget hlen hcomponents => simp_all
  | @shrBorrowDeadRight _ _ _ β σ htarget hdead hcompat =>
      cases hcp with
      | var hsource htarget hconstraint => simp_all
      | @shrBorrow _ _ δ τ hcopySource hcopyTarget =>
          injection htarget.symm.trans hcopySource
          subst_vars
          have hlive : BC.LftLive Γ δ := by
            simpa [BC.LftLiveOpt] using hal.1
          exact (hΓ.not_live_of_dead hdead hlive).elim
      | lit hcopySource hcopyTarget => simp_all
      | tuple hcopySource hcopyTarget hlen hcomponents => simp_all
      | shrLoan hcopySource hcopyInner => simp_all
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot |
      mutBorrowDeadRight | shrLoanLeft | mutLoanRight =>
      cases hcp with
      | var hsource htarget hconstraint => simp_all
      | lit _ _ => simp_all
      | shrBorrow _ _ => simp_all
      | tuple _ _ _ _ => simp_all
      | shrLoan _ _ => simp_all
  | adt =>
      simp_all
  | cons =>
      simp_all
  | consAdt =>
      simp_all
  | adtStruct =>
      simp_all
termination_by sizeOf σ
decreasing_by
  subst_vars
  simp
  omega

private theorem BC.Values.AllLive.get {Γ : LftCtx}
    {τs : List BC.Value}
    (h : BC.Values.AllLive Γ τs) (i : Nat) (hi : i < τs.length) :
    BC.Value.AllLive Γ τs[i] := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Value.sharedCopy (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {ρ : BC.Path}
    {v : Value} {τ τ' : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hread : EnvRead Ω ρ v)
    (hal : Value.AllLive Γ v)
    (hrel : SharedSubtypeVT D Δ Γ v τ)
    (halτ : BC.Value.AllLive Γ τ)
    (hcp : BC.Copy Δ.toBC τ τ') :
    Value.ExactCopyResult D Δ Γ Ω v τ' := by
  induction hrel generalizing Ω ρ τ' with
  | @lit _ _ _ lv hv hτ =>
      subst hv
      subst hτ
      cases hcp with
      | var hsource htarget hconstraint =>
          cases lv <;> simp [BC.Literal.Val.toType] at hsource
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
      | tuple hsource htarget hlen hcomponents =>
          cases lv with
          | bool _ => simp [BC.Literal.Val.toType] at hsource
          | u32 _ => simp [BC.Literal.Val.toType] at hsource
          | i32 _ => simp [BC.Literal.Val.toType] at hsource
      | shrLoan hsource hinner =>
          cases lv with
          | bool _ => simp [BC.Literal.Val.toType] at hsource
          | u32 _ => simp [BC.Literal.Val.toType] at hsource
          | i32 _ => simp [BC.Literal.Val.toType] at hsource
  | var hv hτ hcontains =>
      rename_i source τ name inner
      obtain ⟨target, hcopy, htoTarget, _,
          hinvariant⟩ :=
        Value.exactCopy hD hwf hread (.var hv hτ) hcp
          (sizeOf source + 1) (Nat.lt_succ_self _)
      exact ⟨target, hcopy, htoTarget, hinvariant⟩
  | @tuple Γ' _ _ _ _ hv hτ hlenShared hrels ih =>
      subst hv
      subst hτ
      cases hcp with
      | var hsource htarget hconstraint => simp_all
      | tuple hsource htarget hlenCopy hcopies =>
          subst τ'
          injection hsource
          subst_vars
          rename_i vs τs τs'
          classical
          have build : ∀ i, (hi : i ≤ vs.length) →
              ∃ outs : List Value,
                outs.length = i ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length),
                  Copy Δ Γ' (vs.get ⟨j, by omega⟩)
                    (outs.get ⟨j, hjOut⟩)) ∧
                (∀ j (hj : j < i) (hjOut : j < outs.length),
                  ToBC (outs.get ⟨j, hjOut⟩)
                    (τs'.get ⟨j, by omega⟩)) ∧
                Env.WellFormedAndLive D Δ Γ'
                  (Env.consAnonList outs.reverse Ω) := by
            intro i hi
            induction i with
            | zero =>
                exact ⟨[], rfl, (fun _ hj _ => by omega),
                  (fun _ hj _ => by omega), by simpa using hwf⟩
            | succ i ihi =>
                have hiVs : i < vs.length := by omega
                obtain ⟨outs, hlenOut, hcopyOut, htoOut, hwfOut⟩ :=
                  ihi (by omega)
                have hreadComp : EnvRead Ω
                    ⟨ρ.pos, ρ.projs ++ [.field i]⟩ vs[i] :=
                  hread.append
                    (Read.fieldTuple rfl
                      (List.getElem?_eq_getElem hiVs) rfl
                      (Read.base rfl rfl))
                have hreadHeld : EnvRead
                    (Env.consAnonList outs.reverse Ω)
                    ⟨outs.length + ρ.pos,
                      ρ.projs ++ [.field i]⟩ vs[i] := by
                  simpa only [List.length_reverse] using
                    (consAnonList_envRead_shift
                      (held := outs.reverse) (Ω := Ω)
                      (k := ρ.pos) (P := ρ.projs ++ [.field i])
                      (r := vs[i])).2 hreadComp
                obtain ⟨out, hcopyOne, htoOne, hwfOne⟩ :=
                  ih i hiVs hwfOut hreadHeld
                    (Values.AllValidLifetimes.get hal i hiVs)
                    (BC.Values.AllLive.get halτ i (by omega))
                    (hcopies i (by omega))
                refine ⟨outs ++ [out], by simp [hlenOut],
                  ?_, ?_, ?_⟩
                · intro j hj hjOut
                  by_cases hji : j < i
                  · convert hcopyOut j hji (by omega) using 1
                    simp only [List.get_eq_getElem]
                    exact List.getElem_append_left (by omega)
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using hcopyOne
                · intro j hj hjOut
                  by_cases hji : j < i
                  · convert htoOut j hji (by omega) using 1
                    simp only [List.get_eq_getElem]
                    exact List.getElem_append_left (by omega)
                  · have hjiEq : j = i := by omega
                    subst j
                    simpa [hlenOut] using htoOne
                · simpa [List.reverse_append, Env.consAnonList] using hwfOne
          obtain ⟨outs, hlenOut, hcopyOut, htoOut, hwfOut⟩ :=
            build vs.length (by omega)
          exact ⟨.tuple outs,
            .tuple rfl rfl hlenOut.symm
              (fun i hi => hcopyOut i hi (by omega)),
            .tuple rfl rfl (by omega)
              (fun i hi => htoOut i (by omega) hi),
            wf_tuple_of_stack hwfOut⟩
      | lit hsource htarget => simp at hsource
      | shrBorrow hsource htarget => simp at hsource
      | shrLoan hsource hinner => simp at hsource
  | @shrBorrow Γ' _ _ ℓ P α₀ τ₀ α β τ_b τ
      hv hτ hge hshared =>
      subst hv
      subst hτ
      cases hcp with
      | var hsource htarget hconstraint => simp_all
      | @shrBorrow _ _ δ τ hsource htarget =>
          subst τ'
          injection hsource
          subst_vars
          let copied :=
            Value.shrBorrow ℓ P δ τ (some δ) τ
          have hcopy : Copy Δ Γ'
              (.shrBorrow ℓ P α₀ τ₀ α τ_b) copied :=
            .shrBorrow rfl rfl hshared hge
          have hwfτb :
              BC.Value.WellFormed D Δ.toBC τ := by
            have h := (hwf.wellFormed_of_envRead hread).2.2.1
            exact (BC.SharedSubtype.wellFormed_compat hD hshared).1.mp h
          have hwtCopied : copied.WellFormed D Δ Γ' :=
            ⟨.refl rfl, .refl rfl, hwfτb, hwfτb⟩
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
              hloan, hα₀γ, hpe, hrel₀⟩ :=
            hwf.sbToSl hread
          have hrootLoan := hloan.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl))
          obtain ⟨ρ_out, hreadOut⟩ :=
            hpe.outputEnvRead hrootLoan
          have hrel' : SharedSubtypeVT D Δ Γ' v' τ :=
            SharedSubtypeVT.trans hwf.declsWf
              (hwf.wellFormed_of_envRead hreadOut)
              hrel₀ hshared
          exact ⟨copied, hcopy, .shrBorrow rfl rfl,
            wf_consAnon_shrBorrow_existing
              hwf hwtCopied halCopied
              ⟨π_l, π', γ, v_l, v', hloan,
                .trans hge hα₀γ,
                hpe.deref_mono hge, hrel'⟩⟩
      | lit hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
      | shrLoan hsource hinner => simp at hsource
  | @shrLoan _ _ _ ℓ α β v_inner τ
      hv hτ hinner ih =>
      subst hv
      subst hτ
      cases hcp with
      | var hsource htarget hconstraint => simp_all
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
      | tuple hsource htarget hlen hcomponents => simp at hsource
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
  | shrLoanRight hτ hinner ih =>
      subst hτ
      cases hcp with
      | var hsource htarget hconstraint => simp_all
      | shrLoan hsource hcpInner =>
          injection hsource
          subst_vars
          obtain ⟨target, hcopy, htoTarget, hinvariant⟩ :=
            ih hwf hread hal halτ.2 hcpInner
          exact ⟨target, hcopy, htoTarget, hinvariant⟩
      | lit hsource htarget => simp at hsource
      | shrBorrow hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
  | shrBorrowDeadRight hτ hdead hcompat =>
      subst hτ
      cases hcp with
      | var hsource htarget hconstraint => simp_all
      | shrBorrow hsource htarget =>
          injection hsource
          subst_vars
          exact (hwf.lftWf.not_live_of_dead hdead
            (by
              have h := halτ.1
              change BC.LftLive _ _ at h
              exact h)).elim
      | lit hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
      | shrLoan hsource hinner => simp at hsource
  | deadShrBorrow hv hτ hge hshared =>
      subst hv
      subst hτ
      cases hcp with
      | var hsource htarget hconstraint => simp_all
      | shrBorrow hsource htarget =>
          injection hsource
          subst_vars
          have hwt := hwf.wellFormed_of_envRead hread
          have hnone :=
            hwt.deadShrBorrow_lifetime_eq_none hwf.lftWf hal
          subst hnone
          exact (hwf.lftWf.not_le_none
            (by
              have h := halτ.1
              change BC.LftLive _ _ at h
              exact h) hge).elim
      | lit hsource htarget => simp at hsource
      | tuple hsource htarget hlen hcomponents => simp at hsource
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
      | var hsource htarget hconstraint => simp_all
      | lit _ _ => simp_all
      | shrBorrow _ _ => simp_all
      | tuple _ _ _ _ => simp_all
      | shrLoan _ _ => simp_all
  | adt hv hτ hshared =>
      -- The shared view is a folded ADT, which `BC.Copy` cannot consume.
      subst_vars
      cases hcp <;> simp_all
  | cons hv hτ hshared hlen hcomponents =>
      -- The shared view is a constructor application, which `BC.Copy` cannot consume.
      subst_vars
      cases hcp <;> simp_all

theorem opCopy_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ τ' : BC.Value}
    {π : BC.Path}
    (hinv : Env.CoreSimInvariant D Δ Γ held Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcp : BC.Copy Δ.toBC τ τ') :
    CoreOpSimHeld D Δ Γ held Ω (.copy p) τ' Ω.toBC := by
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
    Value.sharedCopy hwf.declsWf hwf hread hal hrel halτ hcp
  refine ⟨Ω, target,
    EvalOp.copy rfl hpl hcopy (.refl rfl) rfl,
    ?_, rfl, htoTarget⟩
  exact ⟨by
    simpa [Env.consAnonList] using hwfTarget, hanon⟩

theorem operand_core_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {Ω_r : BC.Env}
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.CoreSimInvariant D Δ Γ held Ω → Ω.toBC = Ω_r →
      CoreOpSimHeld D Δ Γ held Ω op τ Ω_r' := by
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
  | tuple hop hτ henvs hfirst hlast htypes hsteps ih =>
      intro held Ω hinv hΩ
      subst hop
      rename_i ops τs Ωs
      classical
      have build : ∀ i, (hi : i ≤ ops.length) →
          ∃ (vals : List Value) (envs : List Env) (cur : Env),
            ∃ hlenVals : vals.length = i,
            ∃ hlenEnvs : envs.length = i + 1,
            envs[0] = Env.consAnonList held Ω ∧
            envs[i] = Env.consAnonList held cur ∧
            (∀ j (hj : j < i),
              EvalOp D Δ Γ
                (Env.consAnonList (vals.take j).reverse envs[j])
                ops[j] vals[j]
                (Env.consAnonList (vals.take j).reverse envs[j + 1])) ∧
            Env.CoreSimInvariant D Δ Γ (vals.reverse ++ held) cur ∧
            cur.toBC = Ωs[i] ∧
            (∀ j (hj : j < i), ToBC vals[j] τs[j]) := by
        intro i hi
        induction i with
        | zero =>
            refine ⟨[], [Env.consAnonList held Ω], Ω,
              rfl, rfl, rfl, ?_, ?_, hinv, ?_, (fun _ hj => by omega)⟩
            · simp
            · intro j hj
              omega
            · simpa [hfirst] using hΩ
        | succ i ihi =>
            have hiOps : i < ops.length := by omega
            obtain ⟨vals, envs, cur, hlenVals, hlenEnvs,
                henvFirst, henvLast, hevals, hinvCur,
                hcurBC, htos⟩ := ihi (by omega)
            obtain ⟨next, value, heval, hinvNext,
                hnextBC, htoValue⟩ :=
              ih i hiOps hinvCur hcurBC
            refine ⟨vals ++ [value],
              envs ++ [Env.consAnonList held next], next,
              by simp [hlenVals], by simp [hlenEnvs],
              ?_, ?_, ?_, ?_, hnextBC, ?_⟩
            · convert henvFirst using 1
              exact List.getElem_append_left (by omega)
            · simp [hlenEnvs]
            · intro j hj
              by_cases hji : j < i
              · have htake :
                    (vals ++ [value]).take j = vals.take j :=
                  List.take_append_of_le_length (by omega)
                have hjEnv : j < envs.length := by omega
                have hjEnvNew :
                    j < (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have hjVal : j < vals.length := by omega
                have hjValNew : j < (vals ++ [value]).length := by
                  simp [hlenVals]
                  omega
                have hjSuccEnv : j + 1 < envs.length := by omega
                have hjSuccEnvNew :
                    j + 1 <
                      (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have henvJ :
                    (envs ++ [Env.consAnonList held next]).get
                        ⟨j, hjEnvNew⟩ =
                      envs.get ⟨j, hjEnv⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjEnv
                have hvalJ :
                    (vals ++ [value]).get ⟨j, hjValNew⟩ =
                      vals.get ⟨j, hjVal⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjVal
                have henvSucc :
                    (envs ++ [Env.consAnonList held next]).get
                        ⟨j + 1, hjSuccEnvNew⟩ =
                      envs.get ⟨j + 1, hjSuccEnv⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjSuccEnv
                convert hevals j hji using 1
                · rw [htake]
                  exact congrArg
                    (fun env =>
                      Env.consAnonList (vals.take j).reverse env)
                    (by simpa only [List.get_eq_getElem] using henvJ)
                · simpa only [List.get_eq_getElem] using hvalJ
                · rw [htake]
                  exact congrArg
                    (fun env =>
                      Env.consAnonList (vals.take j).reverse env)
                    (by simpa only [List.get_eq_getElem] using henvSucc)
              · have hjiEq : j = i := by omega
                subst j
                have htakeVals : vals.take i = vals :=
                  (List.take_eq_self_iff vals).mpr (by omega)
                have hiEnvNew :
                    i < (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have hiValNew : i < (vals ++ [value]).length := by
                  simp [hlenVals]
                have hiNextEnvNew :
                    i + 1 <
                      (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                have henvCurrent :
                    (envs ++ [Env.consAnonList held next])[i] =
                      Env.consAnonList held cur := by
                  rw [List.getElem_append_left (by omega)]
                  exact henvLast
                have hvalueCurrent :
                    (vals ++ [value])[i] = value := by
                  simp [hlenVals]
                have henvNext :
                    (envs ++ [Env.consAnonList held next])[i + 1] =
                      Env.consAnonList held next := by
                  simp [hlenEnvs]
                have htakeAppend :
                    (vals ++ [value]).take i = vals := by
                  rw [List.take_append_of_le_length (by omega)]
                  exact htakeVals
                have hinput :
                    Env.consAnonList
                        ((vals ++ [value]).take i).reverse
                        (envs ++ [Env.consAnonList held next])[i] =
                      Env.consAnonList (vals.reverse ++ held) cur := by
                  rw [htakeAppend, henvCurrent, consAnonList_append]
                have houtput :
                    Env.consAnonList
                        ((vals ++ [value]).take i).reverse
                        (envs ++ [Env.consAnonList held next])[i + 1] =
                      Env.consAnonList (vals.reverse ++ held) next := by
                  rw [htakeAppend, henvNext, consAnonList_append]
                simpa only [hinput, hvalueCurrent, houtput] using heval
            · simpa [List.reverse_append, List.append_assoc] using
                hinvNext
            · intro j hj
              by_cases hji : j < i
              · convert htos j hji using 1
                exact List.getElem_append_left (by omega)
              · have hjiEq : j = i := by omega
                subst j
                simpa [hlenVals] using htoValue
      obtain ⟨vals, envs, cur, hlenVals, hlenEnvs,
          henvFirst, henvLast, hevals, hinvFinal,
          hcurBC, htos⟩ := build ops.length (by omega)
      obtain ⟨hwfStack, hanon⟩ := hinvFinal
      have hwfPrefix : Env.WellFormedAndLive D Δ Γ
          (Env.consAnonList vals.reverse
            (Env.consAnonList held cur)) := by
        simpa only [consAnonList_append] using hwfStack
      have hwfTuple := wf_tuple_of_stack hwfPrefix
      refine ⟨cur, .tuple vals, ?_, ?_, ?_, ?_⟩
      · exact EvalOp.tuple rfl rfl hlenEnvs henvFirst
          (by simp [henvLast]) hlenVals hevals
      · refine ⟨?_, hanon⟩
        simpa [Env.consAnonList] using hwfTuple
      · simp [hlast] at hcurBC
        exact hcurBC
      · subst hτ
        exact ToBC.tuple rfl rfl (by omega)
          (fun i hi => htos i (by omega))
  | cons hop hτ hmem hn hlenα hlenτ hαsLive hτargsLive hτargsWf henvs
      hfirst hlast htypes hsteps hfieldTypes hlenf hcompatBC ih =>
      intro held Ω hinv hΩ
      subst hop
      rename_i T n αs τargs ops υs τf Ωs
      classical
      have build : ∀ i, (hi : i ≤ ops.length) →
          ∃ (vals : List Value) (envs : List Env) (cur : Env),
            ∃ hlenVals : vals.length = i,
            ∃ hlenEnvs : envs.length = i + 1,
            envs[0] = Env.consAnonList held Ω ∧
            envs[i] = Env.consAnonList held cur ∧
            (∀ j (hj : j < i),
              EvalOp D Δ Γ
                (Env.consAnonList (vals.take j).reverse envs[j])
                ops[j] vals[j]
                (Env.consAnonList (vals.take j).reverse envs[j + 1])) ∧
            Env.CoreSimInvariant D Δ Γ (vals.reverse ++ held) cur ∧
            cur.toBC = Ωs[i] ∧
            (∀ j (hj : j < i), ToBC vals[j] υs[j]) := by
        intro i hi
        induction i with
        | zero =>
            refine ⟨[], [Env.consAnonList held Ω], Ω,
              rfl, rfl, rfl, ?_, ?_, hinv, ?_, (fun _ hj => by omega)⟩
            · simp
            · intro j hj
              omega
            · simpa [hfirst] using hΩ
        | succ i ihi =>
            have hiOps : i < ops.length := by omega
            obtain ⟨vals, envs, cur, hlenVals, hlenEnvs,
                henvFirst, henvLast, hevals, hinvCur,
                hcurBC, htos⟩ := ihi (by omega)
            obtain ⟨next, value, heval, hinvNext,
                hnextBC, htoValue⟩ :=
              ih i hiOps hinvCur hcurBC
            refine ⟨vals ++ [value],
              envs ++ [Env.consAnonList held next], next,
              by simp [hlenVals], by simp [hlenEnvs],
              ?_, ?_, ?_, ?_, hnextBC, ?_⟩
            · convert henvFirst using 1
              exact List.getElem_append_left (by omega)
            · simp [hlenEnvs]
            · intro j hj
              by_cases hji : j < i
              · have htake :
                    (vals ++ [value]).take j = vals.take j :=
                  List.take_append_of_le_length (by omega)
                have hjEnv : j < envs.length := by omega
                have hjEnvNew :
                    j < (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have hjVal : j < vals.length := by omega
                have hjValNew : j < (vals ++ [value]).length := by
                  simp [hlenVals]
                  omega
                have hjSuccEnv : j + 1 < envs.length := by omega
                have hjSuccEnvNew :
                    j + 1 <
                      (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have henvJ :
                    (envs ++ [Env.consAnonList held next]).get
                        ⟨j, hjEnvNew⟩ =
                      envs.get ⟨j, hjEnv⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjEnv
                have hvalJ :
                    (vals ++ [value]).get ⟨j, hjValNew⟩ =
                      vals.get ⟨j, hjVal⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjVal
                have henvSucc :
                    (envs ++ [Env.consAnonList held next]).get
                        ⟨j + 1, hjSuccEnvNew⟩ =
                      envs.get ⟨j + 1, hjSuccEnv⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjSuccEnv
                convert hevals j hji using 1
                · rw [htake]
                  exact congrArg
                    (fun env =>
                      Env.consAnonList (vals.take j).reverse env)
                    (by simpa only [List.get_eq_getElem] using henvJ)
                · simpa only [List.get_eq_getElem] using hvalJ
                · rw [htake]
                  exact congrArg
                    (fun env =>
                      Env.consAnonList (vals.take j).reverse env)
                    (by simpa only [List.get_eq_getElem] using henvSucc)
              · have hjiEq : j = i := by omega
                subst j
                have htakeVals : vals.take i = vals :=
                  (List.take_eq_self_iff vals).mpr (by omega)
                have hiEnvNew :
                    i < (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have hiValNew : i < (vals ++ [value]).length := by
                  simp [hlenVals]
                have hiNextEnvNew :
                    i + 1 <
                      (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                have henvCurrent :
                    (envs ++ [Env.consAnonList held next])[i] =
                      Env.consAnonList held cur := by
                  rw [List.getElem_append_left (by omega)]
                  exact henvLast
                have hvalueCurrent :
                    (vals ++ [value])[i] = value := by
                  simp [hlenVals]
                have henvNext :
                    (envs ++ [Env.consAnonList held next])[i + 1] =
                      Env.consAnonList held next := by
                  simp [hlenEnvs]
                have htakeAppend :
                    (vals ++ [value]).take i = vals := by
                  rw [List.take_append_of_le_length (by omega)]
                  exact htakeVals
                have hinput :
                    Env.consAnonList
                        ((vals ++ [value]).take i).reverse
                        (envs ++ [Env.consAnonList held next])[i] =
                      Env.consAnonList (vals.reverse ++ held) cur := by
                  rw [htakeAppend, henvCurrent, consAnonList_append]
                have houtput :
                    Env.consAnonList
                        ((vals ++ [value]).take i).reverse
                        (envs ++ [Env.consAnonList held next])[i + 1] =
                      Env.consAnonList (vals.reverse ++ held) next := by
                  rw [htakeAppend, henvNext, consAnonList_append]
                simpa only [hinput, hvalueCurrent, houtput] using heval
            · simpa [List.reverse_append, List.append_assoc] using
                hinvNext
            · intro j hj
              by_cases hji : j < i
              · convert htos j hji using 1
                exact List.getElem_append_left (by omega)
              · have hjiEq : j = i := by omega
                subst j
                simpa [hlenVals] using htoValue
      obtain ⟨vals, envs, cur, hlenVals, hlenEnvs,
          henvFirst, henvLast, hevals, hinvFinal,
          hcurBC, htos⟩ := build ops.length (by omega)
      obtain ⟨hwfStack, hanon⟩ := hinvFinal
      have hwfPrefix : Env.WellFormedAndLive D Δ Γ
          (Env.consAnonList vals.reverse
            (Env.consAnonList held cur)) := by
        simpa only [consAnonList_append] using hwfStack
      -- the field values are compatible with the declared field types: the BC
      -- premise gives `Compat τf[k] τs[k]` and `htos` converts `vals[k]` to
      -- `τs[k]`
      have hcompat : ∀ k (hk : k < vals.length) (hk' : k < τf.length),
          CompatType D vals[k] τf[k] := by
        intro k hk hk'
        have hto := htos k (by omega)
        exact ⟨_, hto, BC.Compat.symm (hcompatBC k (by omega))⟩
      have hwfCons :=
        wf_cons_of_stack (T := T) (n := n) (αs := αs.map Option.some)
          (τargs := τargs)
          hwfPrefix hmem hn (by simpa using hlenα) hlenτ hfieldTypes
          (by omega) hcompat
          (by
            intro α hα
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
            exact hαsLive a ha)
          hτargsLive
      refine ⟨cur,
        .adt T (some n) true (αs.map Option.some) τargs
          (αs.map Option.some) τargs vals,
        ?_, ?_, ?_, ?_⟩
      · exact EvalOp.cons rfl rfl hmem hn hlenα hlenτ hαsLive hτargsLive
          hτargsWf hlenEnvs henvFirst (by simp [henvLast]) hlenVals hevals
          hfieldTypes (by omega)
          (fun k hk => hcompat k hk (by omega))
      · refine ⟨?_, hanon⟩
        simpa [Env.consAnonList] using hwfCons hτargsWf
      · simp [hlast] at hcurBC
        exact hcurBC
      · subst hτ
        exact ToBC.cons rfl (by omega)
          (fun k hk => htos k (by omega)) rfl
theorem operand_core_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ Ω.toBC op τ Ω_r')
    (hinv : Env.CoreSimInvariant D Δ Γ [] Ω) :
    CoreOpSim D Δ Γ Ω op τ Ω_r' := by
  simpa [CoreOpSimHeld, CoreOpSim, Env.consAnonList] using
    (operand_core_sim_held hbc hinv rfl)

theorem opLit_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {lv : Literal}
    (hinv : Env.CoreSimInvariant D Δ Γ [] Ω) :
    CoreOpSim D Δ Γ Ω (.lit lv) lv.toType Ω.toBC := by
  simpa [CoreOpSimHeld, CoreOpSim, Env.consAnonList] using
    (opLit_sim_held (held := []) hinv)

theorem opMove_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {π : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.CoreSimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ π)
    (hmv : τ.isMoveable D Δ.toBC)
    (hwr : BC.EnvWrite Ω.toBC π (.bot τ) Ω_r') :
    CoreOpSim D Δ Γ Ω (.move p) τ Ω_r' := by
  simpa [CoreOpSimHeld, CoreOpSim, Env.consAnonList] using
    (opMove_sim_held (held := []) hinv hacc hmv hwr)

theorem opCopy_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ τ' : BC.Value} {π : BC.Path}
    (hinv : Env.CoreSimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcp : BC.Copy Δ.toBC τ τ') :
    CoreOpSim D Δ Γ Ω (.copy p) τ' Ω.toBC := by
  simpa [CoreOpSimHeld, CoreOpSim, Env.consAnonList] using
    (opCopy_sim_held (held := []) hinv hacc hcp)

end BorrowCheck.LLBCA
