import BorrowCheck.LLBCA.Proofs.RetargetLinks
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedPlace
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.MutBorrowReloc
import BorrowCheck.LLBCA.Proofs.Sim.Operand
import BorrowCheck.LLBCA.Proofs.ReorganizationSubtype


namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

inductive SharedWriteRead : Value → PathElems → Value → Prop where
  | base : ∀ {v out : Value} {Pi : PathElems},
      Pi = [] → out = v → SharedWriteRead v Pi out
  | derefBox : ∀ {v inner out : Value} {Pi Q : PathElems},
      v = .box inner → Pi = .deref :: Q →
      SharedWriteRead inner Q out →
      SharedWriteRead v Pi out
  | derefMutBorrow : ∀ {v current out : Value}
      {Pi Q : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p current →
      Pi = .deref :: Q →
      SharedWriteRead current Q out →
      SharedWriteRead v Pi out
  | shrLoan : ∀ {v inner out : Value} {Pi Q : PathElems}
      {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan ℓ α inner → Pi = .loan :: Q →
      SharedWriteRead inner Q out →
      SharedWriteRead v Pi out
  | virtualBottom : ∀ {v inner out : Value}
      {Pi Q : PathElems} {τ : BC.Value},
      v = .bot (some inner) τ → Pi = .bot :: Q →
      SharedWriteRead inner Q out →
      SharedWriteRead v Pi out
  | fieldFst : ∀ {v left right out : Value}
      {Pi Q : PathElems},
      v = .pair left right → Pi = .fst :: Q →
      SharedWriteRead left Q out →
      SharedWriteRead v Pi out
  | fieldSnd : ∀ {v left right out : Value}
      {Pi Q : PathElems},
      v = .pair left right → Pi = .snd :: Q →
      SharedWriteRead right Q out →
      SharedWriteRead v Pi out

theorem SharedWriteRead.toRead {v out : Value}
    {Pi : PathElems}
    (hread : SharedWriteRead v Pi out) :
    Read v Pi out := by
  induction hread with
  | base hPi hout => exact Read.base hPi hout
  | derefBox hv hPi hinner ih =>
      exact Read.derefBox hv hPi ih
  | derefMutBorrow hv hPi hinner ih =>
      exact Read.derefMutBorrow hv hPi ih
  | shrLoan hv hPi hinner ih =>
      exact Read.shrLoan hv hPi ih
  | virtualBottom hv hPi hinner ih =>
      exact Read.bot hv hPi ih
  | fieldFst hv hPi hinner ih =>
      exact Read.fieldFst hv hPi ih
  | fieldSnd hv hPi hinner ih =>
      exact Read.fieldSnd hv hPi ih

theorem SharedWriteRead.split {v₀ v₂ : Value}
    {P₀ P₁ : PathElems}
    (hread : SharedWriteRead v₀ (P₀ ++ P₁) v₂) :
    ∃ v₁,
      SharedWriteRead v₀ P₀ v₁ ∧
      SharedWriteRead v₁ P₁ v₂ := by
  induction P₀ generalizing v₀ with
  | nil =>
      exact ⟨v₀, .base rfl rfl, hread⟩
  | cons e P ih =>
      cases hread with
      | base hP hv => simp at hP
      | derefBox hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .derefBox hv rfl hleft, hright⟩
      | derefMutBorrow hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .derefMutBorrow hv rfl hleft, hright⟩
      | shrLoan hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .shrLoan hv rfl hleft, hright⟩
      | virtualBottom hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .virtualBottom hv rfl hleft, hright⟩
      | fieldFst hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .fieldFst hv rfl hleft, hright⟩
      | fieldSnd hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .fieldSnd hv rfl hleft, hright⟩

theorem sharedWriteRead_ancestor_descendable
    {root accessed mid : Value} {Pi Q : PathElems}
    (haccess : SharedWriteRead root Pi accessed)
    (hmid : Read root Q mid)
    (hprefix : Q <+: Pi)
    (hne : Q ≠ Pi) :
    (∃ inner, mid = .box inner) ∨
    (∃ k α₀ α τ_p current,
      mid = .mutBorrow k α₀ α τ_p current) ∨
    (∃ inner τ, mid = .bot (some inner) τ) ∨
    (∃ left right, mid = .pair left right) ∨
    (∃ k α inner, mid = .shrLoan k α inner) := by
  obtain ⟨suffix, rfl⟩ := hprefix
  obtain ⟨mid', hleft, hright⟩ := haccess.split
  have heq := Read.det hleft.toRead hmid
  subst mid'
  cases suffix with
  | nil => exact (hne (by simp)).elim
  | cons e suffix =>
      cases hright with
      | base hP hv => simp at hP
      | derefBox hv hP hinner =>
          exact Or.inl ⟨_, hv⟩
      | derefMutBorrow hv hP hinner =>
          exact Or.inr (Or.inl ⟨_, _, _, _, _, hv⟩)
      | shrLoan hv hP hinner =>
          exact Or.inr (Or.inr (Or.inr
            (Or.inr ⟨_, _, _, hv⟩)))
      | virtualBottom hv hP hinner =>
          exact Or.inr (Or.inr (Or.inl ⟨_, _, hv⟩))
      | fieldFst hv hP hinner =>
          exact Or.inr (Or.inr
            (Or.inr (Or.inl ⟨_, _, hv⟩)))
      | fieldSnd hv hP hinner =>
          exact Or.inr (Or.inr
            (Or.inr (Or.inl ⟨_, _, hv⟩)))

theorem placeEval_shared_read_current
    {Γ : LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : BC.Projs} {capa : Capa}
    (hpe : PlaceEval Γ Ω π v P capa v' π') :
    capa = .noShrDeref →
    ∃ Pi : PathElems,
      π' = ⟨π.pos, π.projs ++ Pi⟩ ∧
      SharedWriteRead v Pi v' := by
  induction hpe with
  | base hP hv =>
      intro hcapa
      subst hv
      exact ⟨[], by simp, SharedWriteRead.base rfl rfl⟩
  | derefBox hv hP hinner ih =>
      intro hcapa
      obtain ⟨Pi, hpath, hread⟩ := ih hcapa
      exact ⟨.deref :: Pi, by
        rw [hpath]
        simp [List.append_assoc],
        SharedWriteRead.derefBox hv rfl hread⟩
  | derefMutBorrow hv hP hallow hinner ih =>
      intro hcapa
      obtain ⟨Pi, hpath, hread⟩ := ih hcapa
      exact ⟨.deref :: Pi, by
        rw [hpath]
        simp [List.append_assoc],
        SharedWriteRead.derefMutBorrow hv rfl hread⟩
  | derefMutBorrowDerefCapa hv hP hk hle hinner ih =>
      intro hcapa
      subst hcapa
      cases hk
  | derefShrBorrow hv hloan hPk hallow hinner ih =>
      intro hcapa
      subst hcapa
      rcases hallow with hallow | ⟨β, hallow, hle⟩
      · cases hallow
      · cases hallow
  | enterDeadMutBorrow hv hallow hinner ih =>
      intro hcapa
      subst hcapa
      rcases hallow with hallow | ⟨β, hallow⟩
      · cases hallow
      · cases hallow
  | enterDeadShrBorrow hv hallow hinner ih =>
      intro hcapa
      subst hcapa
      rcases hallow with hallow | ⟨β, hallow⟩
      · cases hallow
      · cases hallow
  | enterSharedLoan hv hk hinner ih =>
      intro hcapa
      obtain ⟨Pi, hpath, hread⟩ := ih hcapa
      exact ⟨.loan :: Pi, by
        rw [hpath]
        simp [List.append_assoc],
        SharedWriteRead.shrLoan hv rfl hread⟩
  | enterVirtualMutLoan hv hallow hinner ih =>
      intro hcapa
      subst hcapa
      rcases hallow with hallow | ⟨β, hallow⟩
      · cases hallow
      · cases hallow
  | enterFakeMutLoan hv hallow hinner ih =>
      intro hcapa
      subst hcapa
      rcases hallow with hallow | ⟨β, hallow⟩
      · cases hallow
      · cases hallow
  | enterVirtualBottom hv hinner ih =>
      intro hcapa
      obtain ⟨Pi, hpath, hread⟩ := ih hcapa
      exact ⟨.bot :: Pi, by
        rw [hpath]
        simp [List.append_assoc],
        SharedWriteRead.virtualBottom hv rfl hread⟩
  | fieldFst hv hP hinner ih =>
      intro hcapa
      obtain ⟨Pi, hpath, hread⟩ := ih hcapa
      exact ⟨.fst :: Pi, by
        rw [hpath]
        simp [List.append_assoc],
        SharedWriteRead.fieldFst hv rfl hread⟩
  | fieldSnd hv hP hinner ih =>
      intro hcapa
      obtain ⟨Pi, hpath, hread⟩ := ih hcapa
      exact ⟨.snd :: Pi, by
        rw [hpath]
        simp [List.append_assoc],
        SharedWriteRead.fieldSnd hv rfl hread⟩

theorem writeExists_of_place_shared_current
    {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {i : Nat} {Pi : PathElems}
    (hpl : Place Γ Ω p .noShrDeref v ⟨i, Pi⟩) :
    ∀ new, ∃ Ω', EnvWrite Ω ⟨i, Pi⟩ new Ω' := by
  intro new
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi', hpath, hread⟩ :=
        placeEval_shared_read_current hpe rfl
      simp only [Path.mk.injEq, List.nil_append] at hpath
      obtain ⟨hpos, hprojs⟩ := hpath
      subst hpos
      subst hprojs
      obtain ⟨out, hwrite⟩ :=
        read_write_exists hread.toRead new
      exact ⟨_, EnvWrite.base hlook hwrite rfl⟩

theorem placeEval_toBC_noShrDeref_current
    {Γ : LftCtx} {Ω : Env}
    (hΓ : LftCtxWellFormed Γ)
    {σ : BC.Value} {P : BC.Projs}
    {capa : BC.Capa} {τ : BC.Value}
    {Pi : PathElems}
    (hacc : BC.Access Γ σ P capa τ Pi) :
    capa = .noShrDeref →
    ∀ (v : Value) (pre : Path),
      v.WellFormed Γ →
      v.AllValidLifetimes Γ →
      ToBC v σ →
      ∃ v',
        PlaceEval Γ Ω pre v P .noShrDeref v'
          ⟨pre.pos, pre.projs ++ Pi⟩ ∧
        ToBC v' τ := by
  induction hacc with
  | base hP hτ hPi =>
      intro hcapa v pre hwf hal hto
      subst hP
      subst hτ
      subst hPi
      exact ⟨v, by
        simpa using
          PlaceEval.base (Ω := Ω) (π := pre) rfl rfl,
        hto⟩
  | derefBox hv hP hPi hinner ih =>
      intro hcapa v pre hwf hal hto
      subst hv
      subst hP
      subst hPi
      obtain ⟨inner, rfl, htoInner⟩ :=
        toBC_box_inv hto
      obtain ⟨out, hpe, htoOut⟩ :=
        ih hcapa inner (pre ++ [PathElem.deref])
          hwf hal htoInner
      exact ⟨out, by
        simpa [List.append_assoc] using
          PlaceEval.derefBox
            (Ω := Ω) (π := pre) rfl rfl hpe,
        htoOut⟩
  | derefMutBorrow hv hP hPi hallow hinner ih =>
      intro hcapa v pre hwf hal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_mutBorrow_inv hto with
        ⟨k, α₀, current, rfl, htoCurrent⟩ |
        ⟨inner, rfl⟩
      · obtain ⟨out, hpe, htoOut⟩ :=
          ih hcapa current (pre ++ [PathElem.deref])
            hwf.2.2 hal.2.2.2 htoCurrent
        refine ⟨out, ?_, htoOut⟩
        simpa [List.append_assoc] using
          PlaceEval.derefMutBorrow
            (Ω := Ω) (π := pre) rfl rfl
            (Or.inr (Or.inr rfl)) hpe
      · have hnone :=
          hwf.deadMutBorrow_lifetime_eq_none hΓ hal
        simp at hnone
  | derefSharedBorrow hv hP hPi hallow hinner ih =>
      intro hcapa
      subst hcapa
      rcases hallow with hallow | ⟨β, hallow, hle⟩
      · cases hallow
      · cases hallow
  | enterMutableLoan hv hdead hallow hP hPi hinner ih =>
      intro hcapa
      subst hcapa
      rcases hallow with hallow | ⟨β, hallow⟩
      · cases hallow
      · cases hallow
  | enterSharedLoan hv hk hP hPi hinner ih =>
      intro hcapa v pre hwf hal hto
      subst hv
      subst hP
      subst hPi
      obtain ⟨k, inner, rfl, htoInner⟩ :=
        toBC_shrLoan_inv hto
      obtain ⟨out, hpe, htoOut⟩ :=
        ih hcapa inner (pre ++ [PathElem.loan])
          hwf hal.2 htoInner
      exact ⟨out, by
        simpa [List.append_assoc] using
          PlaceEval.enterSharedLoan
            (Ω := Ω) (π := pre) rfl
            (by decide) hpe,
        htoOut⟩
  | fieldFst hv hP hPi hinner ih =>
      intro hcapa v pre hwf hal hto
      subst hv
      subst hP
      subst hPi
      obtain ⟨left, right, rfl, htoLeft, htoRight⟩ :=
        toBC_pair_inv hto
      obtain ⟨out, hpe, htoOut⟩ :=
        ih hcapa left (pre ++ [PathElem.fst])
          hwf.1 hal.1 htoLeft
      exact ⟨out, by
        simpa [List.append_assoc] using
          PlaceEval.fieldFst
            (Ω := Ω) (π := pre) rfl rfl hpe,
        htoOut⟩
  | fieldSnd hv hP hPi hinner ih =>
      intro hcapa v pre hwf hal hto
      subst hv
      subst hP
      subst hPi
      obtain ⟨left, right, rfl, htoLeft, htoRight⟩ :=
        toBC_pair_inv hto
      obtain ⟨out, hpe, htoOut⟩ :=
        ih hcapa right (pre ++ [PathElem.snd])
          hwf.2 hal.2 htoRight
      exact ⟨out, by
        simpa [List.append_assoc] using
          PlaceEval.fieldSnd
            (Ω := Ω) (π := pre) rfl rfl hpe,
        htoOut⟩

theorem access_toBC_noShrDeref_current
    {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hbc :
      BC.EnvAccess Γ Ω.toBC p .noShrDeref τ
        ⟨i_r, Pi⟩) :
    ∃ v i_l,
      Place Γ Ω p .noShrDeref v ⟨i_l, Pi⟩ ∧
      ToBC v τ ∧ Value.AllLive Γ v := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      simp only [Path.mk.injEq] at hpath
      obtain ⟨hpos, hPi⟩ := hpath
      subst hPi
      obtain ⟨i_l, root, hfind_l, hlook_l, htoEq⟩ :=
        Ω.toBC_resolve hfind hlook
      obtain ⟨entry, hentry, hvalue⟩ :=
        Option.map_eq_some_iff.mp hlook_l
      have halRoot : root.AllValidLifetimes Γ :=
        hvalue ▸ hwf.allLive entry
          (List.mem_of_getElem? hentry)
      have hwfRoot : root.WellFormed Γ :=
        hvalue ▸ hwf.bindingsWf entry
          (List.mem_of_getElem? hentry)
      have htoRoot : ToBC root _ := ToBC.total root
      rw [htoEq] at htoRoot
      obtain ⟨v, hpe, htoV⟩ :=
        placeEval_toBC_noShrDeref_current
          hwf.lftWf hacc rfl root ⟨i_l, []⟩
          hwfRoot halRoot htoRoot
      obtain ⟨Pi', hpath', hread⟩ :=
        placeEval_shared_read_current hpe rfl
      exact ⟨v, i_l,
        Place.base hfind_l hlook_l (by simpa using hpe),
        htoV, Value.AllLive.read halRoot hread.toRead⟩

theorem EnvWrite.read_written_current
    {Ω Ω' : Env} {π : Path} {v : Value}
    (hwrite : EnvWrite Ω π v Ω') :
    EnvRead Ω' π v := by
  cases hwrite with
  | base hlook hwriteValue hΩ =>
      subst hΩ
      exact EnvRead.base
        (Env.lookup_update_self hlook)
        (Write.readback hwriteValue)

theorem envWrite_toBC_noShrDeref_current
    {Γ : LftCtx} {Ω Ω_l' : Env}
    {Ω_r' : BC.Env} {p : BC.Place}
    {i_l i_r : Nat} {Pi : PathElems}
    {v new : Value} {τ nt : BC.Value}
    (hpl : Place Γ Ω p .noShrDeref v ⟨i_l, Pi⟩)
    (hacc :
      BC.EnvAccess Γ Ω.toBC p .noShrDeref τ
        ⟨i_r, Pi⟩)
    (hwrite : EnvWrite Ω ⟨i_l, Pi⟩ new Ω_l')
    (hwriteBC :
      BC.EnvWrite Ω.toBC ⟨i_r, Pi⟩ nt Ω_r')
    (htoNew : ToBC new nt) :
    Ω_l'.toBC = Ω_r' := by
  cases hacc with
  | @base i_r₀ σ Pi₀ hfind_r hlook_r haccInner hpath =>
      simp only [Path.mk.injEq] at hpath
      obtain ⟨hir, hPi⟩ := hpath
      subst hir
      subst hPi
      obtain ⟨i, root, hfind, hlook, htoEq⟩ :=
        Ω.toBC_resolve hfind_r hlook_r
      cases hpl with
      | base hfind_l hlook_l hpe =>
          obtain ⟨Pi_l, hpath_l, hread_l⟩ :=
            placeEval_shared_read_current hpe rfl
          simp only [Path.mk.injEq,
            List.nil_append] at hpath_l
          obtain ⟨hil, hPi_l⟩ := hpath_l
          subst hil
          subst hPi_l
          have hi : i = i_l :=
            Option.some.inj (hfind.symm.trans hfind_l)
          subst i
          cases hwrite with
          | @base old_l out_l hlook_wl hwrite_l hΩl =>
              have hold_l : root = old_l :=
                Option.some.inj
                  (hlook.symm.trans hlook_wl)
              subst old_l
              cases hwriteBC with
              | @base old_r out_r hlook_wr hwrite_r hΩr =>
                  subst hΩl
                  subst hΩr
                  have hσ :=
                    Option.some.inj
                      (hlook_r.symm.trans hlook_wr)
                  subst old_r
                  have htoOld : ToBC root σ := by
                    have hto := ToBC.total root
                    rw [htoEq] at hto
                    exact hto
                  have htoOut :=
                    write_toBC_along_access haccInner
                      (Or.inr rfl) htoOld htoNew
                      hwrite_l hwrite_r
                  obtain ⟨b_l, hget_l, hbval⟩ :=
                    Option.map_eq_some_iff.mp hlook_wl
                  obtain ⟨b_r, hget_r, hbrval⟩ :=
                    Option.map_eq_some_iff.mp hlook_wr
                  obtain ⟨x_r, old_r⟩ := b_r
                  subst hbval
                  subst hbrval
                  have hx : x_r = p.var := by
                    rw [BC.Env.findVarPos,
                      List.findIdx?_eq_some_iff_getElem] at hfind_r
                    obtain ⟨hlt, hp, hbefore⟩ := hfind_r
                    have hget :
                        Ω.toBC.bindings[i_r] =
                          (x_r, old_r) :=
                      Option.some.inj
                        ((List.getElem?_eq_getElem hlt).symm.trans
                          hget_r)
                    rw [hget] at hp
                    simpa using hp
                  subst x_r
                  have hupdate :=
                    bindingsToBC_update htoOut.toBC_eq
                      hfind_l hget_l hfind_r hget_r
                  change Ω.bindings[i_l]? = some b_l at hget_l
                  have hget_r' :
                      (bindingsToBC Ω.bindings)[i_r]? =
                        some (p.var, old_r) := hget_r
                  unfold Env.toBC Env.update
                    BC.Env.update
                  simp only [hget_l, hget_r']
                  exact congrArg BC.Env.mk hupdate

theorem SharedWriteRead.write_freshSharedLoan_subtype
    {Γ : LftCtx} {root accessed out v_l : Value}
    {Pi : PathElems} {Λ : Finset LoanId}
    {ℓ : LoanId} {α : Lifetime}
    (hread : SharedWriteRead root Pi accessed)
    (hwrite :
      Write root Pi (.shrLoan ℓ (some α) v_l) out)
    (hsub : Subtype Γ Λ accessed v_l)
    (hvalid : root.loanSet ⊆ Λ)
    (hfresh : ℓ ∉ Λ)
    (hfreshValue : ℓ ∉ v_l.loanSet)
    (hnoBot : PathElem.bot ∉ Pi) :
    Subtype Γ Λ root out := by
  generalize hnew :
    Value.shrLoan ℓ (some α) v_l = new at hwrite
  induction hwrite generalizing accessed Λ v_l with
  | base hPi hout =>
      subst hout
      cases hread with
      | base hPi' hvalue =>
          subst_vars
          refine Subtype.transRule hsub ?_
          rw [Finset.union_eq_left.mpr hvalid]
          exact Subtype.shrLoanRight rfl rfl hfresh
            hfreshValue (Subtype.refl rfl)
      | _ => simp_all
  | @derefBox _ _ _ inner inner' _ _ hroot hPi
      hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | derefBox hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with _ hrest
          subst hrest
          rename_i inner headEq
          have hvalidInner : inner.loanSet ⊆ Λ := by
            simpa [Value.loanSet, Value.loans] using hvalid
          exact Subtype.box rfl rfl
            (ih hreadInner hsub hvalidInner hfresh
              hfreshValue (by simpa using hnoBot) rfl)
      | _ => simp_all
  | @derefMutBorrow _ _ _ k α₀ α' τ_p current
      current' _ _ hroot hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | derefMutBorrow hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with _ hrest
          subst hrest
          rename_i current k α₀ α' τ_p headEq
          have hk : k ∈ Λ := by
            exact hvalid (by
              simp [Value.loanSet, Value.loans])
          have hvalidInner : current.loanSet ⊆ Λ := by
            intro j hj
            exact hvalid (by
              rw [Value.loanSet_mutBorrow]
              exact Finset.mem_insert_of_mem hj)
          have hinnerSub :=
            ih hreadInner hsub hvalidInner hfresh
              hfreshValue (by simpa using hnoBot) rfl
          exact Subtype.mutBorrow rfl rfl
            (BC.LftLe.refl rfl) (BC.Subtype.refl rfl)
            (by simpa [Finset.insert_eq_of_mem hk] using
              hinnerSub)
      | _ => simp_all
  | deadMutBorrow hroot hPi hout hwriteInner ih =>
      exact (hnoBot (by rw [hPi]; simp)).elim
  | deadShrBorrow hroot hPi hout hwriteInner ih =>
      exact (hnoBot (by rw [hPi]; simp)).elim
  | virtualMutLoan hroot hPi hout hwriteInner ih =>
      cases hread with
      | base _ hv => simp_all
      | _ => simp_all
  | fakeMutLoan hroot hPi hout hwriteInner ih =>
      cases hread with
      | base _ hv => simp_all
      | _ => simp_all
  | bot hroot hPi hout hwriteInner ih =>
      exact (hnoBot (by rw [hPi]; simp)).elim
  | @shrLoan _ _ _ current current' k β _ _ hroot
      hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | shrLoan hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with _ hrest
          subst hrest
          rename_i current k β headEq
          have hk : k ∈ Λ := by
            exact hvalid (by
              simp [Value.loanSet, Value.loans])
          have hvalidInner : current.loanSet ⊆ Λ := by
            intro j hj
            exact hvalid (by
              rw [Value.loanSet_shrLoan]
              exact Finset.mem_insert_of_mem hj)
          have hinnerSub :=
            ih hreadInner hsub hvalidInner hfresh
              hfreshValue (by simpa using hnoBot) rfl
          exact Subtype.shrLoan rfl rfl
            (BC.LftLe.refl rfl)
            (by simpa [Finset.insert_eq_of_mem hk] using
              hinnerSub)
      | _ => simp_all
  | @fieldFst _ _ _ left right left' _ _ hroot hPi
      hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | fieldFst hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with _ hrest
          subst hrest
          rename_i left rightFixed headEq
          have hvalidLeft : left.loanSet ⊆ Λ := by
            exact fun j hj => hvalid (by
              rw [Value.loanSet_pair]
              exact Finset.mem_union_left _ hj)
          have hvalidRight : rightFixed.loanSet ⊆ Λ := by
            exact fun j hj => hvalid (by
              rw [Value.loanSet_pair]
              exact Finset.mem_union_right _ hj)
          have hleftSub :=
            ih hreadInner hsub hvalidLeft hfresh
              hfreshValue (by simpa using hnoBot) rfl
          exact Subtype.pair rfl rfl
            (by simpa [Finset.union_eq_left.mpr hvalidRight]
              using hleftSub)
            (Subtype.refl rfl)
      | _ => simp_all
  | @fieldSnd _ _ _ left right right' _ _ hroot hPi
      hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | fieldSnd hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with _ hrest
          subst hrest
          rename_i left right headEq
          have hvalidLeft : left.loanSet ⊆ Λ := by
            exact fun j hj => hvalid (by
              rw [Value.loanSet_pair]
              exact Finset.mem_union_left _ hj)
          have hvalidRight : right.loanSet ⊆ Λ := by
            exact fun j hj => hvalid (by
              rw [Value.loanSet_pair]
              exact Finset.mem_union_right _ hj)
          have hrightSub :=
            ih hreadInner hsub hvalidRight hfresh
              hfreshValue (by simpa using hnoBot) rfl
          exact Subtype.pair rfl rfl
            (Subtype.refl rfl)
            (by
              simpa [Finset.union_eq_left.mpr hvalidLeft]
                using hrightSub)
      | _ => simp_all

theorem Write.source_mutBorrow_of_target
    {source new : Value} {Pi : PathElems}
    {k : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {current : Value}
    (hwrite :
      Write source Pi new
        (.mutBorrow k α₀ α τ_p current))
    (hPi : Pi ≠ []) :
    ∃ sourceCurrent,
      source = .mutBorrow k α₀ α τ_p sourceCurrent := by
  cases hwrite with
  | base hPi' hout => exact (hPi hPi').elim
  | derefMutBorrow hsource hpath hout hinner =>
      injection hout
      subst_vars
      exact ⟨_, rfl⟩
  | _ => simp_all

theorem Write.not_sharedBorrow_target_nonempty
    {source new : Value} {Pi : PathElems}
    {k : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    (hwrite :
      Write source Pi new
        (.shrBorrow k P α₀ τ₀ α τ))
    (hPi : Pi ≠ []) :
    False := by
  cases hwrite with
  | base hPi' hout => exact hPi hPi'
  | _ => simp_all

theorem Write.mutBorrowLinked_freshSharedLoan
    {Γ : LftCtx} {Ω : Env}
    {root out accessed v_l : Value} {Pi : PathElems}
    {ℓ : LoanId} {α : Lifetime}
    (haccess : SharedWriteRead root Pi accessed)
    (hwrite :
      Write root Pi (.shrLoan ℓ (some α) v_l) out)
    (hsource : root.MutBorrowLinked Γ Ω)
    (hvalue : v_l.MutBorrowLinked Γ Ω) :
    out.MutBorrowLinked Γ Ω := by
  intro Q k α₀ α' τ_p current hread
  rcases write_read_cases hwrite hread with
    ⟨hdisjoint, hreadSource⟩ |
    ⟨suffix, hQ, hreadNew⟩ |
    ⟨suffix, hPi, hsuffix, mid, hmid, hwriteMid⟩
  · exact hsource hreadSource
  · subst Q
    cases hreadNew with
    | shrLoan hv hP hinner =>
        injection hv
        subst_vars
        exact hvalue hinner
    | _ => simp_all
  · have hprefix : Q <+: Pi := ⟨suffix, hPi.symm⟩
    have hne : Q ≠ Pi := by
      rintro rfl
      exact hsuffix (by simpa using hPi.symm)
    obtain ⟨sourceCurrent, hsourceEq⟩ :=
      hwriteMid.source_mutBorrow_of_target hsuffix
    subst mid
    exact hsource hmid

theorem Write.sharedBorrowLinked_freshSharedLoan
    {Γ : LftCtx} {Ω : Env}
    {root out accessed v_l : Value} {Pi : PathElems}
    {ℓ : LoanId} {α : Lifetime}
    (haccess : SharedWriteRead root Pi accessed)
    (hwrite :
      Write root Pi (.shrLoan ℓ (some α) v_l) out)
    (hsource : root.SharedBorrowLinked Γ Ω)
    (hvalue : v_l.SharedBorrowLinked Γ Ω) :
    out.SharedBorrowLinked Γ Ω := by
  intro Q k P α₀ τ₀ α' τ hread
  rcases write_read_cases hwrite hread with
    ⟨hdisjoint, hreadSource⟩ |
    ⟨suffix, hQ, hreadNew⟩ |
    ⟨suffix, hPi, hsuffix, mid, hmid, hwriteMid⟩
  · exact hsource hreadSource
  · subst Q
    cases hreadNew with
    | shrLoan hv hP hinner =>
        injection hv
        subst_vars
        exact hvalue hinner
    | _ => simp_all
  · have hprefix : Q <+: Pi := ⟨suffix, hPi.symm⟩
    have hne : Q ≠ Pi := by
      rintro rfl
      exact hsuffix (by simpa using hPi.symm)
    exact (hwriteMid.not_sharedBorrow_target_nonempty
      hsuffix).elim

private theorem list_split_at_shared
    {A : Type _} (xs : List A) (i : Nat) (a : A)
    (hget : xs[i]? = some a) :
    xs = xs.take i ++ a :: xs.drop (i + 1) := by
  have hlt : i < xs.length := by
    by_contra hnot
    rw [not_lt] at hnot
    rw [List.getElem?_eq_none hnot] at hget
    simp at hget
  have heq : xs[i] = a := by
    have hsome :=
      (List.getElem?_eq_getElem hlt).symm.trans hget
    exact Option.some.inj hsome
  have hdrop :
      xs.drop i = a :: xs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hlt, heq]
  conv_lhs =>
    rw [← List.take_append_drop i xs, hdrop]

private theorem BindingRetargets.reflAt
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive Γ Ω)
    {b : TypedBinder} {v : Value} {π : Path}
    (hread : EnvRead Ω π v) :
    BindingRetargets Γ Ω (b, v) (b, v) := by
  exact ⟨rfl, fun _ => rfl, Subtype.refl rfl,
    hwf.allLive_of_envRead hread,
    hwf.wellTyped_of_envRead hread,
    (hwf.wellTyped_of_envRead hread).mutLoanLinked,
    hwf.mutBorrowLinked_of_envRead hread,
    hwf.sharedBorrowLinked_of_envRead hread⟩

private theorem RetargetedBindings.reflFrom
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (pre suffix : List (TypedBinder × Value))
    (hbindings : Ω.bindings = pre ++ suffix)
    (Λ : Finset LoanId) :
    RetargetedBindings Γ Ω Λ suffix suffix := by
  induction suffix generalizing pre Λ with
  | nil =>
      exact RetargetedBindings.nil
  | cons entry tail ih =>
      obtain ⟨b, v⟩ := entry
      have hget :
          Ω.bindings[pre.length]? = some (b, v) := by
        rw [hbindings]
        simp
      have hlook : Ω.lookup pre.length = some v := by
        unfold Env.lookup
        rw [hget]
        rfl
      have hread : EnvRead Ω ⟨pre.length, []⟩ v :=
        EnvRead.base hlook (Read.base rfl rfl)
      have htailBindings :
          Ω.bindings =
            (pre ++ [(b, v)]) ++ tail := by
        simpa [List.append_assoc] using hbindings
      cases hb : b.binder with
      | anon =>
          exact RetargetedBindings.anon hb
            (BindingRetargets.reflAt hwf hread)
            (ih (pre ++ [(b, v)]) htailBindings Λ)
      | named x =>
          exact RetargetedBindings.named hb
            (BindingRetargets.reflAt hwf hread)
            (Subtype.refl rfl)
            (ih (pre ++ [(b, v)]) htailBindings
              (Λ ∪ v.loanSet))

theorem RetargetedBindings.updateNamed
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive Γ Ω)
    {i : Nat} {b : TypedBinder} {old out : Value}
    {x : String}
    (hget : Ω.bindings[i]? = some (b, old))
    (hb : b.binder = .named x)
    (hsub : Subtype Γ Ω.loanSet old out)
    (halOut : Value.AllValidLifetimes Γ out)
    (hwfOut : Value.WellFormed Γ out)
    (hmutOut : out.MutBorrowLinked Γ Ω)
    (hsharedOut : out.SharedBorrowLinked Γ Ω) :
    RetargetedBindings Γ Ω Ω.loanSet
      Ω.bindings (Ω.update i out).bindings := by
  let pre := Ω.bindings.take i
  let tail := Ω.bindings.drop (i + 1)
  have hsplit :
      Ω.bindings = pre ++ (b, old) :: tail := by
    exact list_split_at_shared Ω.bindings i (b, old) hget
  have hlook : Ω.lookup i = some old := by
    unfold Env.lookup
    rw [hget]
    rfl
  have hreadOld : EnvRead Ω ⟨i, []⟩ old :=
    EnvRead.base hlook (Read.base rfl rfl)
  have htargetRel :
      BindingRetargets Γ Ω (b, old) (b, out) := by
    refine ⟨rfl, ?_, hsub, halOut, hwfOut,
      hwfOut.mutLoanLinked, hmutOut, hsharedOut⟩
    intro hAnon
    rw [hb] at hAnon
    cases hAnon
  have htail :
      RetargetedBindings Γ Ω
        (Ω.loanSet ∪ out.loanSet) tail tail := by
    apply RetargetedBindings.reflFrom hwf
      (pre ++ [(b, old)]) tail
    simpa [List.append_assoc] using hsplit
  have hselected :
      RetargetedBindings Γ Ω Ω.loanSet
        ((b, old) :: tail) ((b, out) :: tail) :=
    RetargetedBindings.named hb htargetRel hsub htail
  have hprefix :
      ∀ (before front : List (TypedBinder × Value)),
        Ω.bindings =
          before ++ front ++ (b, old) :: tail →
        RetargetedBindings Γ Ω Ω.loanSet
          (front ++ (b, old) :: tail)
          (front ++ (b, out) :: tail) := by
    intro before front
    induction front generalizing before with
    | nil =>
        intro hbindings
        exact hselected
    | cons entry rest ih =>
        intro hbindings
        obtain ⟨b₀, v₀⟩ := entry
        have hget₀ :
            Ω.bindings[before.length]? =
              some (b₀, v₀) := by
          rw [hbindings]
          simp
        have hlook₀ :
            Ω.lookup before.length = some v₀ := by
          unfold Env.lookup
          rw [hget₀]
          rfl
        have hread₀ :
            EnvRead Ω ⟨before.length, []⟩ v₀ :=
          EnvRead.base hlook₀ (Read.base rfl rfl)
        have hrestBindings :
            Ω.bindings =
              (before ++ [(b₀, v₀)]) ++
                rest ++ (b, old) :: tail := by
          simpa [List.append_assoc] using hbindings
        have hrest :=
          ih (before ++ [(b₀, v₀)]) hrestBindings
        have hsubset : v₀.loanSet ⊆ Ω.loanSet :=
          hread₀.loanSet_subset
        have hctx :
            Ω.loanSet ∪ v₀.loanSet = Ω.loanSet :=
          Finset.union_eq_left.mpr hsubset
        cases hb₀ : b₀.binder with
        | anon =>
            exact RetargetedBindings.anon hb₀
              (BindingRetargets.reflAt hwf hread₀)
              hrest
        | named y =>
            apply RetargetedBindings.named hb₀
              (BindingRetargets.reflAt hwf hread₀)
              (Subtype.refl rfl)
            simpa [hctx] using hrest
  have hrelation :=
    hprefix [] pre (by simpa [pre, tail] using hsplit)
  have hlt : i < Ω.bindings.length := by
    by_contra hnot
    rw [not_lt] at hnot
    rw [List.getElem?_eq_none hnot] at hget
    simp at hget
  have hpreLength : pre.length = i := by
    simp [pre, List.length_take, Nat.min_eq_left hlt.le]
  have henv :
      Ω = ⟨pre ++ (b, old) :: tail⟩ := by
    cases Ω
    congr
  have hupdate :
      (Ω.update i out).bindings =
        pre ++ (b, out) :: tail := by
    rw [henv, ← hpreLength, Env.update_prefix_head]
  rw [hsplit, hupdate]
  exact hrelation

theorem sharedLoan_write_retargetedBindings_current
    {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v_a v_l : Value}
    {i : Nat} {Pi : PathElems} {ℓ : LoanId}
    {α : Lifetime}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hpl : Place Γ Ω p .noShrDeref v_a ⟨i, Pi⟩)
    (hsub : Subtype Γ Ω.loanSet v_a v_l)
    (hal_l : Value.AllValidLifetimes Γ v_l)
    (hmut_l : v_l.MutBorrowLinked Γ Ω)
    (hshared_l : v_l.SharedBorrowLinked Γ Ω)
    (hα : BC.LftLive Γ α)
    (hfreshΩ : Ω.FreshLoan ℓ)
    (hfreshValue : ℓ ∉ v_l.loanSet)
    (hwrite :
      EnvWrite Ω ⟨i, Pi⟩
        (.shrLoan ℓ (some α) v_l) Ω')
    (hnoBot : PathElem.bot ∉ Pi) :
    RetargetedBindings Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi₀, hpath, hreadA⟩ :=
        placeEval_shared_read_current hpe rfl
      simp only [Path.mk.injEq, List.nil_append] at hpath
      obtain ⟨rfl, rfl⟩ := hpath
      cases hwrite with
      | @base old out hlook' hwriteValue hΩ =>
          change Ω.lookup i = some old at hlook'
          obtain rfl : old = _ :=
            Option.some.inj (hlook'.symm.trans hlook)
          subst hΩ
          obtain ⟨binding, hget⟩ :
              ∃ binding,
                Ω.bindings[i]? = some (binding, old) := by
            have hlookup := hlook
            unfold Env.lookup at hlookup
            rcases hentry : Ω.bindings[i]? with
              _ | ⟨binding, value⟩
            · rw [hentry] at hlookup
              simp at hlookup
            · rw [hentry] at hlookup
              simp only [Option.map_some] at hlookup
              injection hlookup with hvalue
              subst value
              exact ⟨binding, rfl⟩
          have hb : binding.binder = .named p.var := by
            rw [Env.findVarPos,
              List.findIdx?_eq_some_iff_getElem] at hfind
            obtain ⟨hlt, hnamed, hbefore⟩ := hfind
            have hentry :=
              Option.some.inj
                ((List.getElem?_eq_getElem hlt).symm.trans hget)
            rw [hentry] at hnamed
            simpa using hnamed
          have hrootRead : EnvRead Ω ⟨i, []⟩ old :=
            EnvRead.base hlook (Read.base rfl rfl)
          have hrootSub : Subtype Γ Ω.loanSet old out :=
            hreadA.write_freshSharedLoan_subtype
              hwriteValue hsub hrootRead.loanSet_subset
              (by
                unfold Env.FreshLoan at hfreshΩ
                simpa [Env.loanSet] using hfreshΩ)
              hfreshValue hnoBot
          have hwfOut : out.WellFormed Γ :=
            (hwf.wellTyped_of_envRead hrootRead).subtype
              hrootSub
          have halOut : out.AllValidLifetimes Γ :=
            Value.AllLive.write
              (hwf.allLive_of_envRead hrootRead)
              hwriteValue
              ⟨by simpa [BC.LftLiveOpt] using hα, hal_l⟩
          have hmutOut : out.MutBorrowLinked Γ Ω :=
            hwriteValue.mutBorrowLinked_freshSharedLoan
              hreadA
              (hwf.mutBorrowLinked_of_envRead hrootRead)
              hmut_l
          have hsharedOut : out.SharedBorrowLinked Γ Ω :=
            hwriteValue.sharedBorrowLinked_freshSharedLoan
              hreadA
              (hwf.sharedBorrowLinked_of_envRead hrootRead)
              hshared_l
          exact RetargetedBindings.updateNamed hwf hget hb
            hrootSub halOut hwfOut hmutOut hsharedOut

theorem sharedLoan_write_preserves_current
    {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v_a v_l : Value}
    {i : Nat} {Pi : PathElems} {ℓ : LoanId}
    {α : Lifetime}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hpl : Place Γ Ω p .noShrDeref v_a ⟨i, Pi⟩)
    (hsub : Subtype Γ Ω.loanSet v_a v_l)
    (hal_l : Value.AllValidLifetimes Γ v_l)
    (hmut_l : v_l.MutBorrowLinked Γ Ω)
    (hshared_l : v_l.SharedBorrowLinked Γ Ω)
    (hα : BC.LftLive Γ α)
    (hfreshΩ : Ω.FreshLoan ℓ)
    (hfreshValue : ℓ ∉ v_l.loanSet)
    (hwrite :
      EnvWrite Ω ⟨i, Pi⟩
        (.shrLoan ℓ (some α) v_l) Ω') :
    PathElem.bot ∉ Pi →
    Env.WellFormedAndLive Γ Ω' := by
  intro hnoBot
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi₀, hpath, hreadA⟩ :=
        placeEval_shared_read_current hpe rfl
      simp only [Path.mk.injEq, List.nil_append] at hpath
      obtain ⟨rfl, rfl⟩ := hpath
      cases hwrite with
      | @base old out hlook' hwriteValue hΩ =>
          change Ω.lookup i = some old at hlook'
          obtain rfl : old = _ :=
            Option.some.inj (hlook'.symm.trans hlook)
          subst hΩ
          obtain ⟨binding, hget⟩ :
              ∃ binding,
                Ω.bindings[i]? = some (binding, old) := by
            have hlookup := hlook
            unfold Env.lookup at hlookup
            rcases hentry : Ω.bindings[i]? with
              _ | ⟨binding, value⟩
            · rw [hentry] at hlookup
              simp at hlookup
            · rw [hentry] at hlookup
              simp only [Option.map_some] at hlookup
              injection hlookup with hvalue
              subst value
              exact ⟨binding, rfl⟩
          have hb : binding.binder = .named p.var := by
            rw [Env.findVarPos,
              List.findIdx?_eq_some_iff_getElem] at hfind
            obtain ⟨hlt, hnamed, hbefore⟩ := hfind
            have hentry :=
              Option.some.inj
                ((List.getElem?_eq_getElem hlt).symm.trans hget)
            rw [hentry] at hnamed
            simpa using hnamed
          have hrootRead : EnvRead Ω ⟨i, []⟩ old :=
            EnvRead.base hlook (Read.base rfl rfl)
          have hrootSub : Subtype Γ Ω.loanSet old out :=
            hreadA.write_freshSharedLoan_subtype
              hwriteValue hsub hrootRead.loanSet_subset
              (by
                unfold Env.FreshLoan at hfreshΩ
                simpa [Env.loanSet] using hfreshΩ)
              hfreshValue hnoBot
          have hwfOut : out.WellFormed Γ :=
            (hwf.wellTyped_of_envRead hrootRead).subtype hrootSub
          have halOut : out.AllValidLifetimes Γ :=
            Value.AllLive.write
              (hwf.allLive_of_envRead hrootRead)
              hwriteValue
              ⟨by simpa [BC.LftLiveOpt] using hα, hal_l⟩
          have hmutOut : out.MutBorrowLinked Γ Ω :=
            hwriteValue.mutBorrowLinked_freshSharedLoan
              hreadA
              (hwf.mutBorrowLinked_of_envRead hrootRead)
              hmut_l
          have hsharedOut : out.SharedBorrowLinked Γ Ω :=
            hwriteValue.sharedBorrowLinked_freshSharedLoan
              hreadA
              (hwf.sharedBorrowLinked_of_envRead hrootRead)
              hshared_l
          have hbindings :=
            RetargetedBindings.updateNamed hwf hget hb
              hrootSub halOut hwfOut hmutOut hsharedOut
          exact hbindings.wellFormedAndLive hwf

private theorem List.mem_of_mem_set_named_shared
    {bindings : List (TypedBinder × Value)}
    {i : Nat} {b b' : TypedBinder}
    {old new v' : Value} {x : String}
    (hget : bindings[i]? = some (b, old))
    (hb : b.binder = .named x)
    (hmem : (b', v') ∈ bindings.set i (b, new))
    (hAnon : b'.binder = .anon) :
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
            simp [hb] at hAnon
          · exact Or.inr hmem
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ,
            List.mem_cons] at hmem ⊢
          rcases hmem with heq | hmem
          · exact Or.inl heq
          · exact Or.inr (ih hget hmem)

theorem Env.AnonDroppable.write_place_shared_current
    {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v new : Value} {π : Path}
    (hdrop : Env.AnonDroppable Γ Ω)
    (hpl : Place Γ Ω p .noShrDeref v π)
    (hwrite : EnvWrite Ω π new Ω') :
    Env.AnonDroppable Γ Ω' := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi, hpath, hread⟩ :=
        placeEval_shared_read_current hpe rfl
      cases hwrite with
      | @base old out hlook' hwriteValue hΩ =>
          subst hΩ
          simp only [List.nil_append] at hpath
          obtain ⟨rfl, rfl⟩ := hpath
          obtain ⟨⟨b, old⟩, hget, hvalue⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hvalue
          have hb : b.binder = .named p.var := by
            rw [Env.findVarPos,
              List.findIdx?_eq_some_iff_getElem] at hfind
            obtain ⟨hlt, hnamed, hbefore⟩ := hfind
            have hentry :=
              Option.some.inj
                ((List.getElem?_eq_getElem hlt).symm.trans hget)
            rw [hentry] at hnamed
            simpa using hnamed
          intro b' v' hmem hAnon
          apply hdrop
          · unfold Env.update at hmem
            rw [hget] at hmem
            exact List.mem_of_mem_set_named_shared
              hget hb hmem hAnon
          · exact hAnon

end BorrowCheck.LLBCA
