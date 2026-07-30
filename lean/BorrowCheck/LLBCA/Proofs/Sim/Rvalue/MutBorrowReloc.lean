/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue.MutBorrowReloc — `wf_mutBorrow_relocate`.

  Creating a fresh mutable borrow: the accessed value `v_c` (at path `⟨i, Pi⟩`) is replaced by a
  fresh mutable loan `.mutLoan ℓ α τ_p`, and a new mutable borrow `.mutBorrow ℓ β τ_p v_c` (holding
  `v_c` as its current value) is prepended as a fresh anonymous binding. This preserves
  `Env.WellFormed`: the new loan/borrow form a matched `relatedMutb` pair (freshness of `ℓ` gives
  uniqueness), and every other loan/borrow relocates as in `MoveReloc` — except reads of the held
  `v_c` now go through the new borrow's `deref` (position 0 gains a leading `deref`).
-/
import BorrowCheck.LLBCA.Proofs.Sim.MoveReloc

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems LftLive LftGe LftLe)

/-! ### Relocation with a mutable-borrow wrapper at position 0 -/

/-- How an `Ω`-path relocates into `consAnon (mutBorrow ℓ β τ_p v_c) Ω'`: shifted by one position,
    or (if under the accessed path `⟨i, Pi⟩`) mapped to position `0` under the borrow's `deref`. -/
def RelocMB (i : Nat) (Pi : PathElems) (σ σ' : Path) : Prop :=
  (σ' = ⟨σ.pos + 1, σ.projs⟩) ∨
  (σ.pos = i ∧ ∃ Q, σ.projs = Pi ++ Q ∧ σ' = ⟨0, PathElem.deref :: Q⟩)

theorem RelocMB.append {i : Nat} {Pi : PathElems} {σ σ' : Path}
    (h : RelocMB i Pi σ σ') (e : PathElem) :
    RelocMB i Pi (σ ++ [e]) (σ' ++ [e]) := by
  rcases h with rfl | ⟨hpos, Q, hprojs, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hpos, Q ++ [e], by
      change σ.projs ++ [e] = Pi ++ (Q ++ [e])
      rw [hprojs]
      simp [List.append_assoc], rfl⟩

/-- `RelocMB` preserves disjointness. -/
theorem relocMB_disj {i : Nat} {Pi : PathElems} {σ_a σ_a' σ_b σ_b' : Path}
    (ha : RelocMB i Pi σ_a σ_a') (hb : RelocMB i Pi σ_b σ_b')
    (hd : BC.Path.Disjoint σ_a σ_b) : BC.Path.Disjoint σ_a' σ_b' := by
  obtain ⟨pa, Aa⟩ := σ_a; obtain ⟨pb, Ab⟩ := σ_b
  simp only [BC.Path.Disjoint, BC.Path.IsPrefix] at hd ⊢
  rcases ha with rfl | ⟨rfl, Qa, rfl, rfl⟩ <;> rcases hb with rfl | ⟨hbi, Qb, hbe, rfl⟩
  · exact ⟨fun h => hd.1 ⟨Nat.succ.inj h.1, h.2⟩, fun h => hd.2 ⟨Nat.succ.inj h.1, h.2⟩⟩
  · subst hbi; subst hbe
    exact ⟨fun h => Nat.succ_ne_zero _ h.1, fun h => Nat.succ_ne_zero _ h.1.symm⟩
  · exact ⟨fun h => Nat.succ_ne_zero _ h.1.symm, fun h => Nat.succ_ne_zero _ h.1⟩
  · subst hbi; subst hbe
    refine ⟨fun h => hd.1 ⟨rfl, ?_⟩, fun h => hd.2 ⟨rfl, ?_⟩⟩
    · exact (List.prefix_self_append_iff).mpr (List.cons_prefix_cons.mp h.2).2
    · exact (List.prefix_self_append_iff).mpr (List.cons_prefix_cons.mp h.2).2

/-- Reading position 0 of `consAnon (mutBorrow ℓ β τ_p v_c) Ω'` under a `deref` corresponds to a
    read under `⟨i, Pi⟩` in `Ω` (through the held `v_c`). -/
theorem relocMB_zero {Ω Ω' : Env} {w v_c r : Value} {Pi Q : PathElems} {i : Nat}
    {ℓ : LoanId} {β : Lifetime} {τ_p : BC.Value}
    (hlook_i : Ω.lookup i = some w) (hReadv : Read w Pi v_c) :
    EnvRead (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω') ⟨0, PathElem.deref :: Q⟩ r ↔
      EnvRead Ω ⟨i, Pi ++ Q⟩ r := by
  rw [consAnon_envRead_zero]
  constructor
  · intro h
    cases h with
    | derefMutBorrow he0 hp hrd =>
        injection he0 with e1 e2 e3 e4; subst e4
        injection hp with _ hq; subst hq
        exact EnvRead.base hlook_i (hReadv.append hrd)
    | base hp _ => simp at hp
    | _ => simp_all
  · intro h
    cases h with
    | base hl hread =>
        rw [hlook_i] at hl; injection hl with ht; subst ht
        obtain ⟨mid, hm, hmr⟩ := hread.split
        have := Read.det hm hReadv; subst this
        exact Read.derefMutBorrow rfl rfl hmr

/-- A non-descendable witness (mutable/shared loan, shared borrow) relocates out of `Ω` into the
    new environment (it can never be an ancestor on the loan-free `.mut` path). -/
theorem relocMB_out_simple {Ω Ω' : Env} {v_c w wit : Value} {i : Nat} {Pi : PathElems}
    {ℓ : LoanId} {α β : Lifetime} {τ_p : BC.Value} {σ : Path}
    (hlook_i : Ω.lookup i = some w) (hReadv : MutRead w Pi v_c)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan ℓ α α τ_p τ_p) Ω')
    (hnd : (∀ x, wit ≠ .box x) ∧ (∀ a b c d, wit ≠ .mutBorrow a b c d) ∧
      (∀ x τ, wit ≠ .bot (some x) τ) ∧ (∀ a b, wit ≠ .pair a b))
    (h : EnvRead Ω σ wit) :
    ∃ σ', RelocMB i Pi σ σ' ∧
      EnvRead (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω') σ' wit := by
  obtain ⟨j, S⟩ := σ
  by_cases hj : j = i
  · subst j
    rcases Classical.em (Pi <+: S) with hpre | hpre
    · obtain ⟨Q, rfl⟩ := hpre
      exact ⟨⟨0, PathElem.deref :: Q⟩, Or.inr ⟨rfl, Q, rfl, rfl⟩,
        (relocMB_zero hlook_i hReadv.toRead).mpr h⟩
    · rcases Classical.em (S <+: Pi) with hpre2 | hpre2
      · have hSne : S ≠ Pi := by rintro rfl; exact hpre List.prefix_rfl
        cases h with
        | base hl0 hrd0 =>
          rw [hlook_i] at hl0; injection hl0 with ht; subst ht
          rcases ancestor_descendable hReadv hrd0 hpre2 hSne with
            ⟨x, hx⟩ | ⟨a, b, c, d, hx⟩ | ⟨x, τ, hx⟩ | ⟨a, b, hx⟩
          · exact absurd hx (hnd.1 x)
          · exact absurd hx (hnd.2.1 a b c d)
          · exact absurd hx (hnd.2.2.1 x τ)
          · exact absurd hx (hnd.2.2.2 a b)
      · have hd : BC.Path.Disjoint ⟨i, Pi⟩ ⟨i, S⟩ :=
          ⟨fun hp => hpre hp.2, fun hp => hpre2 hp.2⟩
        exact ⟨⟨i + 1, S⟩, Or.inl rfl,
          (consAnon_envRead_succ).mpr ((EnvWrite.read_disjoint hwr hd).mpr h)⟩
  · have hd : BC.Path.Disjoint ⟨i, Pi⟩ ⟨j, S⟩ :=
      ⟨fun hp => hj hp.1.symm, fun hp => hj hp.1⟩
    exact ⟨⟨j + 1, S⟩, Or.inl rfl,
      (consAnon_envRead_succ).mpr ((EnvWrite.read_disjoint hwr hd).mpr h)⟩

theorem PlaceEval.relocMB_out {Γ : LftCtx} {Ω Ω' : Env} {v_c w : Value}
    {i : Nat} {Pi : PathElems} {ℓ : LoanId} {α β : Lifetime}
    {τ_p : BC.Value}
    (hlook_i : Ω.lookup i = some w)
    (hReadv : MutRead w Pi v_c)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan ℓ α α τ_p τ_p) Ω')
    {π π' ρ : Path} {u u' : Value} {P : Projs} {k : Capa}
    (hrel : RelocMB i Pi π ρ)
    (h : PlaceEval Γ Ω π u P k u' π') :
    ∃ ρ', RelocMB i Pi π' ρ' ∧
      PlaceEval Γ (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω')
        ρ u P k u' ρ' := by
  induction h generalizing ρ with
  | base hP hu =>
      exact ⟨ρ, hrel, PlaceEval.base hP hu⟩
  | derefBox hu hP _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .deref)
      exact ⟨ρ', hrel', PlaceEval.derefBox hu hP hpe⟩
  | derefMutBorrow hu hP hallow _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .deref)
      refine ⟨ρ', hrel', PlaceEval.derefMutBorrow hu hP ?_ hpe⟩
      rcases hallow with hallow | hallow | hallow
      · exact Or.inl hallow
      · exact Or.inr (Or.inl hallow)
      · exact Or.inr (Or.inr hallow)
  | derefMutBorrowDerefCapa hu hP hk hloan hle _ ih =>
      obtain ⟨ρ_l, _, hloan'⟩ :=
        relocMB_out_simple hlook_i hReadv hwr
          ⟨by simp, by simp, by simp, by simp⟩ hloan
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .deref)
      exact ⟨ρ', hrel',
        PlaceEval.derefMutBorrowDerefCapa hu hP hk hloan' hle hpe⟩
  | derefShrBorrow hu hloan hPk hallow _ ih =>
      obtain ⟨ρ_l, hrel_l, hloan'⟩ :=
        relocMB_out_simple hlook_i hReadv hwr
          ⟨by simp, by simp, by simp, by simp⟩ hloan
      obtain ⟨ρ', hrel', hpe⟩ := ih hrel_l
      exact ⟨ρ', hrel',
        PlaceEval.derefShrBorrow hu hloan' hPk hallow hpe⟩
  | enterSharedLoan hu hk _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .loan)
      exact ⟨ρ', hrel', PlaceEval.enterSharedLoan hu hk hpe⟩
  | enterVirtualMutLoan hu hallow _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .loan)
      exact ⟨ρ', hrel', PlaceEval.enterVirtualMutLoan hu hallow hpe⟩
  | enterVirtualBottom hu _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .bot)
      exact ⟨ρ', hrel', PlaceEval.enterVirtualBottom hu hpe⟩
  | fieldFst hu hP _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .fst)
      exact ⟨ρ', hrel', PlaceEval.fieldFst hu hP hpe⟩
  | fieldSnd hu hP _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .snd)
      exact ⟨ρ', hrel', PlaceEval.fieldSnd hu hP hpe⟩

theorem relocMB_out_mutBorrow_read {Ω Ω' : Env} {v_c w v_cur : Value}
    {i : Nat} {Pi : PathElems} {ℓ ℓ' : LoanId}
    {α β β' : Lifetime} {τ_p τ_p' : BC.Value} {σ : Path}
    (hlook_i : Ω.lookup i = some w) (hReadv : MutRead w Pi v_c)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan ℓ α α τ_p τ_p) Ω')
    (hb : EnvRead Ω σ (.mutBorrow ℓ' β' τ_p' v_cur)) :
    ∃ σ' v_cur', RelocMB i Pi σ σ' ∧
      EnvRead (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω') σ'
        (.mutBorrow ℓ' β' τ_p' v_cur') := by
  obtain ⟨j, S⟩ := σ
  cases hwr with
  | base hlw hWrite hΩ' =>
    obtain rfl : w = _ := Option.some.inj (hlook_i.symm.trans hlw)
    by_cases hj : j = i
    · subst j
      rcases Classical.em (Pi <+: S) with hpre | hpre
      · obtain ⟨Q, rfl⟩ := hpre
        exact ⟨⟨0, PathElem.deref :: Q⟩, v_cur,
          Or.inr ⟨rfl, Q, rfl, rfl⟩,
          (relocMB_zero hlook_i hReadv.toRead).mpr hb⟩
      · rcases Classical.em (S <+: Pi) with hpre' | hpre'
        · obtain ⟨St, rfl⟩ := hpre'
          have hSt : St ≠ [] := by rintro rfl; exact hpre (by simp)
          cases hb with
          | base hlb hrb =>
            rw [hlook_i] at hlb
            injection hlb with heq
            subst heq
            obtain ⟨mid, mid', hRmid, hWmid, hWout⟩ := Write.split hWrite
            obtain rfl := Read.det hRmid hrb
            obtain ⟨Q, v_cur', hPeq, hoeq, hwcur⟩ :=
              hWmid.mutBorrow_inv hSt
            subst hoeq
            refine ⟨⟨i + 1, S⟩, v_cur', Or.inl rfl, ?_⟩
            refine (consAnon_envRead_succ).mpr ?_
            rw [hΩ']
            exact EnvRead.base (Env.lookup_update_self hlook_i)
              (Write.readback hWout)
        · have hd : BC.Path.Disjoint ⟨i, Pi⟩ ⟨i, S⟩ :=
            ⟨fun hp => hpre hp.2, fun hp => hpre' hp.2⟩
          exact ⟨⟨i + 1, S⟩, v_cur, Or.inl rfl,
            (consAnon_envRead_succ).mpr
              ((EnvWrite.read_disjoint
                (EnvWrite.base hlw hWrite hΩ') hd).mpr hb)⟩
    · have hd : BC.Path.Disjoint ⟨i, Pi⟩ ⟨j, S⟩ :=
        ⟨fun hp => hj hp.1.symm, fun hp => hj hp.1⟩
      exact ⟨⟨j + 1, S⟩, v_cur, Or.inl rfl,
        (consAnon_envRead_succ).mpr
          ((EnvWrite.read_disjoint (EnvWrite.base hlw hWrite hΩ') hd).mpr hb)⟩

theorem SharedSubtypeVT.relocMB_out {Γ : LftCtx} {Ω Ω' : Env}
    {v_c w x : Value} {i : Nat} {Pi : PathElems} {ℓ : LoanId}
    {α β : Lifetime} {τ_p τ : BC.Value}
    (hlook_i : Ω.lookup i = some w)
    (hReadv : MutRead w Pi v_c)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan ℓ α α τ_p τ_p) Ω')
    (h : SharedSubtypeVT Γ Ω x τ) :
    SharedSubtypeVT Γ
      (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω') x τ := by
  induction h with
  | lit hv hτ hty => exact .lit hv hτ hty
  | pair hv hτ _ _ ih₁ ih₂ =>
      exact .pair hv hτ (ih₁ hlook_i hwr) (ih₂ hlook_i hwr)
  | mutBorrow hv hτ hEl hge hc _ ih =>
      obtain ⟨π_l, _, hEl'⟩ :=
        relocMB_out_simple hlook_i hReadv hwr
          ⟨by simp, by simp, by simp, by simp⟩ hEl
      exact .mutBorrow hv hτ hEl' hge hc (ih hlook_i hwr)
  | shrBorrow hv hτ hEl hpe _ hle ih =>
      obtain ⟨π_l, hrel_l, hEl'⟩ :=
        relocMB_out_simple hlook_i hReadv hwr
          ⟨by simp, by simp, by simp, by simp⟩ hEl
      obtain ⟨π', hrel', hpe'⟩ :=
        hpe.relocMB_out hlook_i hReadv hwr hrel_l
      exact .shrBorrow hv hτ hEl' hpe' (ih hlook_i hwr) hle
  | mutLoan hv hτ hle hs => exact .mutLoan hv hτ hle hs
  | virtualMutLoan hv hτ hle hs => exact .virtualMutLoan hv hτ hle hs
  | virtualMutLoanSkip hv _ ih =>
      exact .virtualMutLoanSkip hv (ih hlook_i hwr)
  | virtualMutLoanDeadLeft hv hd hs =>
      exact .virtualMutLoanDeadLeft hv hd hs
  | shrLoan hv hτ hle _ ih => exact .shrLoan hv hτ hle (ih hlook_i hwr)
  | box hv hτ _ ih => exact .box hv hτ (ih hlook_i hwr)
  | botBot hv hτ hc => exact .botBot hv hτ hc
  | botEnter hv _ ih => exact .botEnter hv (ih hlook_i hwr)
  | bot hτ _ hc ih => exact .bot hτ (ih hlook_i hwr) hc
  | mutBorrowDeadRight hτ _ hd hc ih =>
      exact .mutBorrowDeadRight hτ (ih hlook_i hwr) hd hc
  | shrBorrowDeadRight hτ _ hd hc ih =>
      exact .shrBorrowDeadRight hτ (ih hlook_i hwr) hd hc
  | mutLoanDeadLeft hv hd hs => exact .mutLoanDeadLeft hv hd hs
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv (ih hlook_i hwr)
  | mutLoanRight hτ _ ih => exact .mutLoanRight hτ (ih hlook_i hwr)
  | shrLoanDeadRight hτ hd _ ih =>
      exact .shrLoanDeadRight hτ hd (ih hlook_i hwr)

/-- A mutable-borrow witness relocates out, header preserved; ancestors on the move path have
    their current value rewritten but keep their BC current-type shape. -/
theorem relocMB_out_mutBorrow {Ω Ω' : Env} {v_c w v_cur : Value} {i : Nat} {Pi : PathElems}
    {τ_v τ_c τ_pB τ_pL : BC.Value} {σ : Path} {ℓ ℓ' : LoanId} {α β β' : Lifetime}
    (hlook_i : Ω.lookup i = some w) (hReadv : MutRead w Pi v_c) (hto : ToBC v_c τ_v)
    (hshape : (BC.Value.mutLoan α τ_pL).shape = τ_v.shape)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan ℓ α α τ_pL τ_pL) Ω')
    (hb : EnvRead Ω σ (.mutBorrow ℓ' β' τ_pB v_cur)) (htc : ToBC v_cur τ_c) :
    ∃ σ' v_cur' τ_c', RelocMB i Pi σ σ' ∧
      EnvRead (Env.consAnon (.mutBorrow ℓ β τ_pL v_c) Ω') σ' (.mutBorrow ℓ' β' τ_pB v_cur') ∧
      ToBC v_cur' τ_c' ∧ τ_c'.shape = τ_c.shape := by
  obtain ⟨j, S⟩ := σ
  cases hwr with
  | base hlw hWrite hΩ' =>
    obtain rfl : w = _ := (Option.some.inj (hlook_i.symm.trans hlw))
    by_cases hj : j = i
    · subst j
      rcases Classical.em (Pi <+: S) with hpre | hpre
      · obtain ⟨Q, rfl⟩ := hpre
        exact ⟨⟨0, PathElem.deref :: Q⟩, v_cur, τ_c, Or.inr ⟨rfl, Q, rfl, rfl⟩,
          (relocMB_zero hlook_i hReadv.toRead).mpr hb, htc, rfl⟩
      · rcases Classical.em (S <+: Pi) with hpre2 | hpre2
        · obtain ⟨St, rfl⟩ := hpre2
          have hSt : St ≠ [] := by rintro rfl; exact hpre (by simp)
          cases hb with
          | base hlb hrb =>
            rw [hlook_i] at hlb; injection hlb with ht; subst ht
            obtain ⟨mid, mid', hRmid, hWmid, hWout⟩ := Write.split hWrite
            obtain rfl := Read.det hRmid hrb
            obtain ⟨m2, hRm2, hRv2⟩ := hReadv.split
            obtain rfl := Read.det hRm2.toRead hrb
            obtain ⟨Q, vc', hPeq, hoeq, hwcur⟩ := hWmid.mutBorrow_inv hSt
            obtain ⟨Q2, hPeq2, hRvcur⟩ := hRv2.toRead.mutBorrow_inv hSt
            injection (hPeq.symm.trans hPeq2) with _ hqq; subst hqq
            obtain ⟨τ_c', htoc', hshc⟩ :=
              toBC_write_shape hwcur hRvcur (ToBC.mutLoan rfl rfl) hto hshape htc
            subst hoeq
            refine ⟨⟨i + 1, S⟩, _, τ_c', Or.inl rfl, ?_, htoc', hshc⟩
            refine (consAnon_envRead_succ).mpr ?_
            rw [hΩ']
            exact EnvRead.base (Env.lookup_update_self hlook_i) (Write.readback hWout)
        · have hd : BC.Path.Disjoint ⟨i, Pi⟩ ⟨i, S⟩ :=
            ⟨fun hp => hpre hp.2, fun hp => hpre2 hp.2⟩
          exact ⟨⟨i + 1, S⟩, v_cur, τ_c, Or.inl rfl,
            (consAnon_envRead_succ).mpr
              ((EnvWrite.read_disjoint (EnvWrite.base hlw hWrite hΩ') hd).mpr hb), htc, rfl⟩
    · have hd : BC.Path.Disjoint ⟨i, Pi⟩ ⟨j, S⟩ :=
        ⟨fun hp => hj hp.1.symm, fun hp => hj hp.1⟩
      exact ⟨⟨j + 1, S⟩, v_cur, τ_c, Or.inl rfl,
        (consAnon_envRead_succ).mpr
          ((EnvWrite.read_disjoint (EnvWrite.base hlw hWrite hΩ') hd).mpr hb), htc, rfl⟩

/-! ### Read classification and relocation into the new environment -/

/-- After writing `nt` at `Pi`, every read at `R` in the result is disjoint from `Pi` (unchanged),
    into the written `nt` (`Pi <+: R`), or at an ancestor `R ⊏ Pi`. -/
theorem write_readI {w w' nt r : Value} {Pi R : PathElems}
    (hW : Write w Pi nt w') (hr : Read w' R r) :
    (BC.PathElems.Disjoint Pi R ∧ Read w R r) ∨
    (∃ St, R = Pi ++ St ∧ Read nt St r) ∨
    (∃ St, Pi = R ++ St ∧ St ≠ [] ∧ ∃ mid, Read w R mid ∧ Write mid St nt r) := by
  rcases Classical.em (Pi <+: R) with hpre | hpre
  · obtain ⟨St, rfl⟩ := hpre
    right; left
    refine ⟨St, rfl, ?_⟩
    obtain ⟨mid, hmid, hmidr⟩ := hr.split
    have : mid = nt := Read.det hmid (Write.readback hW)
    subst this; exact hmidr
  · rcases Classical.em (R <+: Pi) with hpre2 | hpre2
    · obtain ⟨St, rfl⟩ := hpre2
      have hSt : St ≠ [] := by rintro rfl; exact hpre (by simp)
      right; right
      obtain ⟨mid, mid', hReadmid, hWmid, hWouter⟩ := Write.split hW
      refine ⟨St, rfl, hSt, mid, hReadmid, ?_⟩
      have hrb : Read w' R mid' := Write.readback hWouter
      have := Read.det hr hrb; subst this; exact hWmid
    · left
      exact ⟨⟨hpre, hpre2⟩, (Write.read_disjoint_value hW ⟨hpre, hpre2⟩).mp hr⟩

/-- A mutable-loan read in the new environment is either the freshly-written loan (at `⟨i+1, Pi⟩`)
    or an old loan relocated from `Ω`. -/
theorem relocMB_in_mutLoan {Ω : Env} {v_c w : Value} {i : Nat} {Pi : PathElems}
    {ℓ ℓ0 : LoanId} {α α_s0 α0 β : Lifetime}
    {τ_p τ_s0 τ_f0 : BC.Value} {Ω' : Env} {π : Path}
    (hlook_i : Ω.lookup i = some w) (hReadv : MutRead w Pi v_c)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan ℓ α α τ_p τ_p) Ω')
    (h : EnvRead (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω') π
      (.mutLoan ℓ0 α_s0 α0 τ_s0 τ_f0)) :
    (π = ⟨i + 1, Pi⟩ ∧ ℓ0 = ℓ ∧ α_s0 = α ∧ α0 = α ∧
      τ_s0 = τ_p ∧ τ_f0 = τ_p) ∨
    (∃ σ, RelocMB i Pi σ π ∧
      EnvRead Ω σ (.mutLoan ℓ0 α_s0 α0 τ_s0 τ_f0)) := by
  cases hwr with
  | base hlw hWrite hΩ' =>
    obtain rfl : w = _ := Option.some.inj (hlook_i.symm.trans hlw)
    obtain ⟨pos, projs⟩ := π
    cases pos with
    | zero =>
        rw [consAnon_envRead_zero] at h
        cases h with
        | derefMutBorrow he0 hp hrd =>
            injection he0 with e1 e2 e3 e4; subst e4; subst hp
            right
            exact ⟨⟨i, Pi ++ _⟩, Or.inr ⟨rfl, _, rfl, rfl⟩,
              EnvRead.base hlook_i (hReadv.toRead.append hrd)⟩
        | base _ hv => exact absurd hv (by simp)
        | _ => simp_all
    | succ k =>
        rw [consAnon_envRead_succ] at h
        by_cases hk : k = i
        · subst k
          cases h with
          | base hl hread =>
            rw [hΩ', Env.lookup_update_self hlw] at hl; injection hl with ht; subst ht
            rcases write_readI hWrite hread with
              ⟨hdis, hrd⟩ | ⟨St, hR, hrd⟩ | ⟨St, hPi, hSt, mid, hRmid, hWr⟩
            · right; exact ⟨⟨i, projs⟩, Or.inl rfl, EnvRead.base hlook_i hrd⟩
            · -- read into the written mutLoan: must be the fresh loan
              cases hrd with
              | base hp hv =>
                  subst hp; simp only [List.append_nil] at hR; subst hR
                  injection hv with e1 e2 e3 e4 e5
                  subst_vars
                  left
                  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              | _ => simp_all
            · -- ancestor: box/mutBorrow, not a mutLoan
              have hpre2 : projs <+: Pi := ⟨St, hPi.symm⟩
              have hSne : projs ≠ Pi := by rintro rfl; exact hSt (by simpa using hPi.symm)
              rcases write_out_descendable hWr hSt
                (ancestor_descendable hReadv hRmid hpre2 hSne) with
                ⟨x, hx⟩ | ⟨a, b, c, d, hx⟩ |
                ⟨x, τ, hx⟩ | ⟨a, b, hx⟩ <;> simp_all
        · right
          refine ⟨⟨k, projs⟩, Or.inl rfl, ?_⟩
          cases h with
          | base hl hread =>
            rw [hΩ', Env.lookup_update_ne (fun hh => hk hh.symm)] at hl
            exact EnvRead.base hl hread

/-- A mutable-borrow read in the new environment is either the fresh borrow (at `⟨0, []⟩`) or an
    old borrow relocated from `Ω`, with its BC current-type shape related. -/
theorem relocMB_in_mutBorrow {Ω : Env} {v_c w : Value} {i : Nat} {Pi : PathElems}
    {ℓ ℓ0 : LoanId} {α β β0 : Lifetime} {τ_p τ_p0 : BC.Value} {v_cur : Value} {τ_v : BC.Value}
    {Ω' : Env} {π : Path}
    (hlook_i : Ω.lookup i = some w) (hReadv : MutRead w Pi v_c) (hto : ToBC v_c τ_v)
    (hshape : (BC.Value.mutLoan α τ_p).shape = τ_v.shape)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan ℓ α α τ_p τ_p) Ω')
    (h : EnvRead (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω') π (.mutBorrow ℓ0 β0 τ_p0 v_cur)) :
    (π = ⟨0, []⟩ ∧ ℓ0 = ℓ ∧ β0 = β ∧ τ_p0 = τ_p ∧ v_cur = v_c) ∨
    (∃ σ v_cur0, RelocMB i Pi σ π ∧ EnvRead Ω σ (.mutBorrow ℓ0 β0 τ_p0 v_cur0) ∧
      ∀ τ_c0, ToBC v_cur0 τ_c0 → ∃ τ_c, ToBC v_cur τ_c ∧ τ_c.shape = τ_c0.shape) := by
  cases hwr with
  | base hlw hWrite hΩ' =>
    obtain rfl : w = _ := Option.some.inj (hlook_i.symm.trans hlw)
    obtain ⟨pos, projs⟩ := π
    cases pos with
    | zero =>
        rw [consAnon_envRead_zero] at h
        cases h with
        | base hp hv =>
            subst hp; injection hv with e1 e2 e3 e4; subst e1; subst e2; subst e3; subst e4
            left; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        | derefMutBorrow he0 hp hrd =>
            injection he0 with e1 e2 e3 e4; subst e4; subst hp
            right
            exact ⟨⟨i, Pi ++ _⟩, v_cur, Or.inr ⟨rfl, _, rfl, rfl⟩,
              EnvRead.base hlook_i (hReadv.toRead.append hrd),
              fun τ_c0 h0 => ⟨τ_c0, h0, rfl⟩⟩
        | _ => simp_all
    | succ k =>
        rw [consAnon_envRead_succ] at h
        by_cases hk : k = i
        · subst k
          right
          cases h with
          | base hl hread =>
            rw [hΩ', Env.lookup_update_self hlw] at hl; injection hl with ht; subst ht
            rcases write_readI hWrite hread with
              ⟨hdis, hrd⟩ | ⟨St, hR, hrd⟩ | ⟨St, hPi, hSt, mid, hRmid, hWr⟩
            · exact ⟨⟨i, projs⟩, v_cur, Or.inl rfl, EnvRead.base hlook_i hrd,
                fun τ_c0 h0 => ⟨τ_c0, h0, rfl⟩⟩
            · -- into the written mutLoan: not a mutBorrow
              cases hrd with
              | base _ hv => exact absurd hv (by simp)
              | _ => simp_all
            · -- ancestor mutBorrow: shape-rewritten current value
              have hpre2 : projs <+: Pi := ⟨St, hPi.symm⟩
              have hSne : projs ≠ Pi := by rintro rfl; exact hSt (by simpa using hPi.symm)
              rcases ancestor_descendable hReadv hRmid hpre2 hSne with
                ⟨x, rfl⟩ | ⟨a, b, c, d, rfl⟩ |
                ⟨x, τ, rfl⟩ | ⟨a, b, rfl⟩
              · cases hWr with
                | base hp _ => exact absurd hp hSt
                | _ => simp_all
              · obtain ⟨Q, vc', hPeq, hoeq, hwcur⟩ := hWr.mutBorrow_inv hSt
                injection hoeq with e1 e2 e3 e4; subst e1; subst e2; subst e3; subst e4
                have hPi' : Pi = projs ++ St := hPi
                rw [hPi'] at hReadv
                obtain ⟨m2, hRm2, hRv2⟩ := hReadv.split
                obtain rfl := Read.det hRm2.toRead hRmid
                obtain ⟨Q2, hPeq2, hRvcur⟩ := hRv2.toRead.mutBorrow_inv hSt
                injection (hPeq.symm.trans hPeq2) with _ hqq; subst hqq
                refine ⟨⟨i, projs⟩, d, Or.inl rfl, EnvRead.base hlook_i hRmid, ?_⟩
                intro τ_c0 h0
                exact toBC_write_shape hwcur hRvcur (ToBC.mutLoan rfl rfl) hto hshape h0
              · cases hWr with
                | base hp _ => exact absurd hp hSt
                | _ => simp_all
              · cases hWr with
                | base hp _ => exact absurd hp hSt
                | _ => simp_all
        · right
          refine ⟨⟨k, projs⟩, v_cur, Or.inl rfl, ?_, fun τ_c0 h0 => ⟨τ_c0, h0, rfl⟩⟩
          cases h with
          | base hl hread =>
            rw [hΩ', Env.lookup_update_ne (fun hh => hk hh.symm)] at hl
            exact EnvRead.base hl hread

/-- A read whose value is non-descendable and not a mutable loan (e.g. a shared borrow) always
    relocates to an unchanged old read in `Ω`. -/
theorem relocMB_in_simple {Ω Ω' : Env} {v_c w wit : Value} {i : Nat} {Pi : PathElems}
    {ℓ : LoanId} {α β : Lifetime} {τ_p : BC.Value} {π : Path}
    (hlook_i : Ω.lookup i = some w) (hReadv : MutRead w Pi v_c)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan ℓ α α τ_p τ_p) Ω')
    (hnd : (∀ x, wit ≠ .box x) ∧ (∀ a b c d, wit ≠ .mutBorrow a b c d) ∧
      (∀ x τ, wit ≠ .bot (some x) τ) ∧
      (∀ a b, wit ≠ .pair a b) ∧
      (∀ a b c d e, wit ≠ .mutLoan a b c d e))
    (h : EnvRead (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω') π wit) :
    ∃ σ, RelocMB i Pi σ π ∧ EnvRead Ω σ wit := by
  cases hwr with
  | base hlw hWrite hΩ' =>
    obtain rfl : w = _ := Option.some.inj (hlook_i.symm.trans hlw)
    obtain ⟨pos, projs⟩ := π
    cases pos with
    | zero =>
        rw [consAnon_envRead_zero] at h
        cases h with
        | derefMutBorrow he0 hp hrd =>
            injection he0 with e1 e2 e3 e4; subst e4; subst hp
            exact ⟨⟨i, Pi ++ _⟩, Or.inr ⟨rfl, _, rfl, rfl⟩,
              EnvRead.base hlook_i (hReadv.toRead.append hrd)⟩
        | base _ hv => subst hv; exact absurd rfl (hnd.2.1 _ _ _ _)
        | _ => simp_all
    | succ k =>
        rw [consAnon_envRead_succ] at h
        by_cases hk : k = i
        · subst k
          cases h with
          | base hl hread =>
            rw [hΩ', Env.lookup_update_self hlw] at hl; injection hl with ht; subst ht
            rcases write_readI hWrite hread with
              ⟨hdis, hrd⟩ | ⟨St, hR, hrd⟩ | ⟨St, hPi, hSt, mid, hRmid, hWr⟩
            · exact ⟨⟨i, projs⟩, Or.inl rfl, EnvRead.base hlook_i hrd⟩
            · cases hrd with
              | base _ hv =>
                  subst hv
                  exact absurd rfl (hnd.2.2.2.2 _ _ _ _ _)
              | _ => simp_all
            · have hpre2 : projs <+: Pi := ⟨St, hPi.symm⟩
              have hSne : projs ≠ Pi := by rintro rfl; exact hSt (by simpa using hPi.symm)
              rcases write_out_descendable hWr hSt
                (ancestor_descendable hReadv hRmid hpre2 hSne) with
                ⟨x, hx⟩ | ⟨a, b, c, d, hx⟩ |
                ⟨x, τ, hx⟩ | ⟨a, b, hx⟩
              · exact absurd hx (hnd.1 x)
              · exact absurd hx (hnd.2.1 a b c d)
              · exact absurd hx (hnd.2.2.1 x τ)
              · exact absurd hx (hnd.2.2.2.1 a b)
        · refine ⟨⟨k, projs⟩, Or.inl rfl, ?_⟩
          cases h with
          | base hl hread =>
            rw [hΩ', Env.lookup_update_ne (fun hh => hk hh.symm)] at hl
            exact EnvRead.base hl hread

/-! ### Freshness: loan-ids of reads live in the environment -/

/-- Every loan-id occurring in a read value occurs in the environment. -/
theorem envRead_loanId_mem {Ω : Env} {σ : Path} {r : Value} {ℓ0 : LoanId}
    (h : EnvRead Ω σ r) (hℓ : ℓ0 ∈ r.loans) : ℓ0 ∈ Ω.loans := by
  cases h with
  | base hl hread =>
    obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl
    have hsub := Read.loans_subset hread ℓ0 hℓ
    have : ℓ0 ∈ pr.2.loans := by rw [hpr2]; exact hsub
    refine List.mem_flatMap.mpr ⟨pr, List.mem_of_getElem? hpr, this⟩

/-- Reading a mutable loan (a leaf) yields the loan unchanged. -/
theorem read_mutLoan_leaf {ℓ' : LoanId} {α'_s α' : Lifetime}
    {τ'_s τ'_f : BC.Value} {St : PathElems} {r : Value}
    (hr : Read (.mutLoan ℓ' α'_s α' τ'_s τ'_f) St r) :
    r = .mutLoan ℓ' α'_s α' τ'_s τ'_f := by
  cases hr with
  | base _ hv => exact hv
  | _ => simp_all

/-- Reading the vacated slot at or below the accessed path yields the freshly-written loan. -/
theorem Eread_vacated_fresh {Ω Ω' : Env} {v_c w r : Value} {i : Nat} {Pi R : PathElems}
    {ℓ : LoanId} {α β : Lifetime} {τ_p : BC.Value}
    (hlook_i : Ω.lookup i = some w)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan ℓ α α τ_p τ_p) Ω')
    (h : EnvRead (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω') ⟨i + 1, R⟩ r)
    (hpre : Pi <+: R) : r = .mutLoan ℓ α α τ_p τ_p := by
  cases hwr with
  | base hlw hWrite hΩ' =>
    obtain rfl : w = _ := Option.some.inj (hlook_i.symm.trans hlw)
    rw [consAnon_envRead_succ] at h
    cases h with
    | base hl hread =>
      rw [hΩ', Env.lookup_update_self hlw] at hl; injection hl with ht; subst ht
      obtain ⟨St, rfl⟩ := hpre
      obtain ⟨mid, hm, hmr⟩ := hread.split
      have := Read.det hm (Write.readback hWrite); subst this
      exact read_mutLoan_leaf hmr

/-- Relocation is injective on reads that are not the freshly-written loan: two `Ω`-relocations of
    the same source path with non-fresh reads land at the same `E`-path. -/
theorem relocMB_old_inj {Ω Ω' : Env} {v_c w r r' : Value} {i : Nat} {Pi : PathElems}
    {ℓ : LoanId} {α β : Lifetime} {τ_p : BC.Value} {σ π π' : Path}
    (hlook_i : Ω.lookup i = some w)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan ℓ α α τ_p τ_p) Ω')
    (h1 : RelocMB i Pi σ π) (h2 : RelocMB i Pi σ π')
    (hr1 : EnvRead (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω') π r)
    (hr2 : EnvRead (Env.consAnon (.mutBorrow ℓ β τ_p v_c) Ω') π' r')
    (hf1 : r ≠ .mutLoan ℓ α α τ_p τ_p)
    (hf2 : r' ≠ .mutLoan ℓ α α τ_p τ_p) : π = π' := by
  obtain ⟨jp, Ap⟩ := σ
  rcases h1 with rfl | ⟨hi1, Q1, hp1, rfl⟩ <;> rcases h2 with rfl | ⟨hi2, Q2, hp2, rfl⟩
  · rfl
  · -- π = ⟨jp+1, Ap⟩ (inl), π' = ⟨0, deref::Q2⟩ (inr) with jp = i, Ap = Pi ++ Q2
    simp only at hi2 hp2; subst hi2; subst hp2
    exact absurd (Eread_vacated_fresh hlook_i hwr hr1 ⟨Q2, rfl⟩) hf1
  · simp only at hi1 hp1; subst hi1; subst hp1
    exact absurd (Eread_vacated_fresh hlook_i hwr hr2 ⟨Q1, rfl⟩) hf2
  · simp only at hp1 hp2
    obtain rfl := List.append_cancel_left (hp1.symm.trans hp2)
    rfl

/-- Bridge: the BC-layer promise-type liveness predicate implies the invariant's `BCValueAllLive`. -/
theorem bcAllLive_of {Γ : LftCtx} {v : BC.Value} (h : BC.Value.AllLive Γ v) :
    BCValueAllLive Γ v := by
  induction v with
  | lit => exact h
  | pair a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | mutBorrow _ _ _ ihp ihc => exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow _ _ ih => exact ⟨h.1, ih h.2⟩
  | mutLoan _ _ ih => exact ⟨h.1, ih h.2⟩
  | shrLoan _ _ ih => exact ⟨h.1, ih h.2⟩
  | box _ ih => exact ih h
  | bot => exact h

/-- **Creating a fresh mutable borrow preserves the invariant.** Writing the fresh loan
    `.mutLoan ℓ α τ_p` at the accessed path and holding `v_c` in a new borrow `.mutBorrow ℓ β τ_p v_c`
    (as a fresh anonymous binding) preserves `Env.WellFormed`. -/
theorem wf_mutBorrow_relocate {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place} {v_c : Value} {i : Nat}
    {Pi : PathElems} {ℓ : LoanId} {α β : Lifetime} {τ_p σ_c : BC.Value}
    (hwf : Env.WellFormed Γ Ω) (hpl : Place Γ Ω p .mut v_c ⟨i, Pi⟩)
    (hto : ToBC v_c σ_c)
    (hwfτ : BC.Value.AllLive Γ τ_p) (hcompat : BC.Compat τ_p σ_c)
    (hα : LftLive Γ α) (hβ : LftLive Γ β) (hαβ : LftGe Γ α β)
    (hfresh : Ω.FreshLoan ℓ)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.mutLoan ℓ α α τ_p τ_p) Ω') :
    PathElem.bot ∉ Pi →
    WellFormedVal Γ (.mutBorrow ℓ β τ_p v_c) Ω' := by
  /- BLOCKER (documented, not a rule/invariant issue): the commented-out proof below no longer
     type-checks, for two compounding reasons: (a) `WellTyped` now takes an explicit `Env`
     parameter (`WellTyped Γ Ω v`, not `WellTyped Γ v`), so every `hwf.bindingsWt`/`WellTyped.read`
     usage below needs an extra `Ω` argument (a mechanical fix); but (b) once fixed, the
     `bindingsWt` field of the final `WellFormedVal` needs transporting *other* (untouched)
     bindings' `WellTyped Γ Ω q.2` fact to `WellTyped Γ (Env.consAnon (.mutBorrow ℓ β τ_p v_c)
     (Ω.update i w')) q.2` via `WellTyped.mapEnv`, which requires `Ω.MutLoansInto (Env.consAnon
     ...)`. Since this operation introduces the *fresh* loan `ℓ` (per `hfresh`), the combined
     environment's loan set is `Ω.loanSet ∪ {ℓ}`, a strict superset — so `Env.MutLoansInto`'s
     exact loan-set-equality requirement cannot hold here. This is exactly the same
     fresh-loan-growth family documented at `Env.VmlTyped.mutBorrow_relocate`
     (`Sim/Rvalue.lean`); the missing ingredient is a weaker "reachability preserved + one fresh
     loan added" transport principle for `WellTyped` (mirroring the still-unfinished
     `WellTyped.mapEnv`'s partner for growth, which does not exist). Also required for the
     `mutBorrow` case of `WellTyped` itself (its constructor now expects a `HasType`/`Subtype`
     witness, not the older bare form used below). Left as a documented sorry. -/
  sorry
/-
  intro hnoBot
  cases hpl with
  | base hfind hlook0 hpe =>
  obtain ⟨Pi0, hπeq, hReadv0⟩ := place_mut_read hpe rfl
  simp only [Path.mk.injEq, List.nil_append] at hπeq
  obtain ⟨rfl, rfl⟩ := hπeq
  obtain ⟨w0, hlook_i, hReadv⟩ : ∃ w0, Ω.lookup i = some w0 ∧ MutRead w0 Pi v_c :=
    ⟨_, hlook0, hReadv0⟩
  obtain ⟨w', hWrite, hΩ'⟩ :
      ∃ w', Write w0 Pi (.mutLoan ℓ α α τ_p τ_p) w' ∧
        Ω' = Ω.update i w' := by
    cases hwr with
    | base hlw hWrite hΩ' =>
      obtain rfl : w0 = _ := Option.some.inj (hlook_i.symm.trans hlw)
      exact ⟨_, hWrite, hΩ'⟩
  obtain ⟨b, hbmem⟩ : ∃ b, Ω.bindings[i]? = some (b, w0) := by
    have := hlook_i; unfold Env.lookup at this
    rcases hb : Ω.bindings[i]? with _ | ⟨b, x⟩
    · rw [hb] at this; simp at this
    · rw [hb] at this; simp only [Option.map_some] at this
      injection this with hx; subst hx; exact ⟨b, rfl⟩
  have hwt_w : WellTyped Γ w0 := hwf.bindingsWt (b, w0) (List.mem_of_getElem? hbmem)
  have hal_w : Value.AllLive Γ w0 := hwf.allLive (b, w0) (List.mem_of_getElem? hbmem)
  -- shape of the written loan matches the overwritten value
  have hshape : (BC.Value.mutLoan α τ_p).shape = σ_c.shape := by
    simp only [BC.Value.shape]; exact BC.Compat.toShape hcompat
  have hwt_vc : WellTyped Γ v_c := WellTyped.read hwt_w hReadv.toRead
  have hal_vc : Value.AllLive Γ v_c := Value.AllLive.read hal_w hReadv.toRead
  have hbc_τp : BCValueAllLive Γ τ_p := bcAllLive_of hwfτ
  -- WellTyped/AllLive of the written binding `w'`
  have hwt_w' : WellTyped Γ w' :=
    WellTyped.write_pres hwt_w hWrite hReadv.toRead
      (ToBC.mutLoan rfl rfl) hto hshape (WellTyped.mutLoan rfl) hnoBot
  have hal_w' : Value.AllLive Γ w' :=
    Value.AllLive.write hal_w hWrite ⟨hα, hα, hbc_τp, hbc_τp⟩
  subst hΩ'
  refine { lftWf := hwf.lftWf, bindingsWt := ?_, mlToMb := ?_, mbToMl := ?_,
           borrowPromiseCompat := ?_, allLive := ?_, mlUnique := ?_, mbUnique := ?_,
           slUnique := ?_, sbToSl := ?_ }
  · -- bindingsWt
    intro q hq
    simp only [Env.consAnon, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact WellTyped.mutBorrow rfl ⟨σ_c, hto, BC.Subtype.refl rfl⟩ (BC.Compat.symm hcompat) hwt_vc
    · exact update_forall hbmem hwf.bindingsWt hwt_w' q hq
  · -- mlToMb
    intro π_l ℓ0 α_s0 α0 τ_s0 τ_f0 hread
    rcases relocMB_in_mutLoan hlook_i hReadv hwr hread with
      ⟨hπ, hℓ0, hαs0, hα0, hτs0, hτf0⟩ | ⟨σ_l, hrel_l, hEl⟩
    · -- fresh loan: matched by the new borrow at position 0
      subst ℓ0; subst α_s0; subst α0; subst τ_s0; subst τ_f0; subst π_l
      refine ⟨⟨0, []⟩, β, τ_p, v_c, σ_c,
        EnvRead.base (consAnon_lookup_zero _ _) (Read.base rfl rfl), hto, ?_,
        BC.Subtype.refl rfl, BC.Subtype.refl rfl,
        BC.SharedSubtype.refl rfl, BC.Compat.symm hcompat,
        hαβ, BC.LftLe.refl rfl, hβ⟩
      simp [BC.Path.Disjoint, BC.Path.IsPrefix]
    · obtain ⟨σ_b, β', τ_pB, v_cur, τ_c, hEb, htc, hdisj, hrel⟩ := hwf.mlToMb hEl
      obtain ⟨π_b, v_cur', τ_c', hrel_b, hEb', htc', hshc⟩ :=
        relocMB_out_mutBorrow hlook_i hReadv hto hshape hwr hEb htc
      refine ⟨π_b, β', τ_pB, v_cur', τ_c', hEb', htc', relocMB_disj hrel_l hrel_b hdisj, ?_⟩
      exact ⟨hrel.1, hrel.2.1, hrel.2.2.1,
        BC.Compat_iff_shape.mpr (by
          rw [hshc]
          exact BC.Compat_iff_shape.mp hrel.2.2.2.1),
        hrel.2.2.2.2.1, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2⟩
  · -- mbToMl
    intro π_b ℓ0 β0 τ_p0 v_cur hread
    rcases relocMB_in_mutBorrow hlook_i hReadv hto hshape hwr hread with
      ⟨hπ, hℓ0, hβ0, hτp0, hvcur⟩ | ⟨σ_b, v_cur0, hrel_b, hEb, hbridge⟩
    · -- fresh borrow: matched by the new loan at ⟨i+1, Pi⟩
      subst ℓ0; subst β0; subst τ_p0; subst v_cur; subst π_b
      refine ⟨⟨i + 1, Pi⟩, α, α, τ_p, τ_p, σ_c, ?_, hto, ?_,
        BC.Subtype.refl rfl, BC.Subtype.refl rfl,
        BC.SharedSubtype.refl rfl, BC.Compat.symm hcompat,
        hαβ, BC.LftLe.refl rfl, hβ⟩
      · refine (consAnon_envRead_succ).mpr ?_
        have := (EnvWrite.read_append hwr (π' := [])).mpr (Read.base rfl rfl)
        simpa using this
      · simp [BC.Path.Disjoint, BC.Path.IsPrefix]
    · obtain ⟨π_l, α_s0, α0, τ_s0, τ_f0, τ_c0, hEl, htc0, hdisj, hrel⟩ :=
        hwf.mbToMl hEb
      obtain ⟨τ_c, htc, hshc⟩ := hbridge τ_c0 htc0
      obtain ⟨π_l', hrel_l, hEl'⟩ :=
        relocMB_out_simple hlook_i hReadv hwr
          ⟨by simp, by simp, by simp, by simp⟩ hEl
      refine ⟨π_l', α_s0, α0, τ_s0, τ_f0, τ_c, hEl', htc,
        relocMB_disj hrel_l hrel_b hdisj, ?_⟩
      exact ⟨hrel.1, hrel.2.1, hrel.2.2.1,
        BC.Compat_iff_shape.mpr (by
          rw [hshc]
          exact BC.Compat_iff_shape.mp hrel.2.2.2.1),
        hrel.2.2.2.2.1, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2⟩
  · -- borrowPromiseCompat
    intro π ℓ0 β0 τ_p0 v_cur hread
    rcases relocMB_in_mutBorrow hlook_i hReadv hto hshape hwr hread with
      ⟨hπ, hℓ0, hβ0, hτp0, hvcur⟩ | ⟨σ_b, v_cur0, hrel_b, hEb, hbridge⟩
    · subst τ_p0; subst v_cur; exact ⟨σ_c, hto, hcompat⟩
    · obtain ⟨τ_c0, htc0, hcp0⟩ := hwf.borrowPromiseCompat hEb
      obtain ⟨τ_c, htc, hshc⟩ := hbridge τ_c0 htc0
      exact ⟨τ_c, htc, BC.Compat_iff_shape.mpr (by rw [hshc]; exact BC.Compat_iff_shape.mp hcp0)⟩
  · -- allLive
    intro q hq
    simp only [Env.consAnon, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨hβ, hbc_τp, hal_vc⟩
    · exact update_forall hbmem hwf.allLive hal_w' q hq
  · -- mlUnique
    intro π π' ℓ0 α_s0 α0 α_s0' α0' τ_s0 τ_f0 τ_s0' τ_f0' hr hr'
    rcases relocMB_in_mutLoan hlook_i hReadv hwr hr with
      ⟨hπ, hℓe, _, _⟩ | ⟨σ, hrel, hEl⟩ <;>
      rcases relocMB_in_mutLoan hlook_i hReadv hwr hr' with
        ⟨hπ', hℓe', _, _⟩ | ⟨σ', hrel', hEl'⟩
    · rw [hπ, hπ']
    · exact absurd (hℓe ▸ envRead_loanId_mem hEl' (by simp [Value.loans])) hfresh
    · exact absurd (hℓe' ▸ envRead_loanId_mem hEl (by simp [Value.loans])) hfresh
    · obtain rfl := hwf.mlUnique hEl hEl'
      have hf1 :
          (Value.mutLoan ℓ0 α_s0 α0 τ_s0 τ_f0) ≠
            .mutLoan ℓ α α τ_p τ_p := by
        intro h; injection h with e1 _ _ _ _
        exact hfresh (e1 ▸ envRead_loanId_mem hEl (by simp [Value.loans]))
      have hf2 :
          (Value.mutLoan ℓ0 α_s0' α0' τ_s0' τ_f0') ≠
            .mutLoan ℓ α α τ_p τ_p := by
        intro h; injection h with e1 _ _ _ _
        exact hfresh (e1 ▸ envRead_loanId_mem hEl' (by simp [Value.loans]))
      exact (relocMB_old_inj hlook_i hwr hrel hrel' hr hr' hf1 hf2).symm
  · -- mbUnique
    intro π π' ℓ0 β0 β0' τ_p0 τ_p0' u u' hr hr'
    rcases relocMB_in_mutBorrow hlook_i hReadv hto hshape hwr hr with
      ⟨hπ, hℓe, _, _, _⟩ | ⟨σ, u0, hrel, hEb, _⟩ <;>
      rcases relocMB_in_mutBorrow hlook_i hReadv hto hshape hwr hr' with
        ⟨hπ', hℓe', _, _, _⟩ | ⟨σ', u0', hrel', hEb', _⟩
    · rw [hπ, hπ']
    · exact absurd (hℓe ▸ envRead_loanId_mem hEb' (by simp [Value.loans])) hfresh
    · exact absurd (hℓe' ▸ envRead_loanId_mem hEb (by simp [Value.loans])) hfresh
    · obtain rfl := hwf.mbUnique hEb hEb'
      exact (relocMB_old_inj hlook_i hwr hrel hrel' hr hr' (by simp) (by simp)).symm
  · -- slUnique
    intro π π' ℓ0 α0 α0' u u' hr hr'
    obtain ⟨σ, hrel, hEl⟩ := relocMB_in_simple hlook_i hReadv hwr
      ⟨by simp, by simp, by simp, by simp, by simp⟩ hr
    obtain ⟨σ', hrel', hEl'⟩ := relocMB_in_simple hlook_i hReadv hwr
      ⟨by simp, by simp, by simp, by simp, by simp⟩ hr'
    obtain rfl := hwf.slUnique hEl hEl'
    exact (relocMB_old_inj hlook_i hwr hrel hrel' hr hr'
      (by simp) (by simp)).symm
  · -- sbToSl
    intro π_b ℓ0 P α0 τ_b hread
    obtain ⟨σ_b, hrel_b, hEb⟩ := relocMB_in_simple hlook_i hReadv hwr
      ⟨by simp, by simp, by simp, by simp, by simp⟩ hread
    obtain ⟨π_l, π', β0, v_l, v', hEl, hdisj, hle, hpe, hsub⟩ :=
      hwf.sbToSl hEb
    obtain ⟨π_l', hrel_l, hEl'⟩ :=
      relocMB_out_simple hlook_i hReadv hwr
        ⟨by simp, by simp, by simp, by simp⟩ hEl
    obtain ⟨π'', hrel', hpe'⟩ :=
      hpe.relocMB_out hlook_i hReadv hwr hrel_l
    exact ⟨π_l', π'', β0, v_l, v', hEl',
      relocMB_disj hrel_l hrel_b hdisj, hle, hpe',
      ⟨hsub.1.relocMB_out hlook_i hReadv hwr, hsub.2⟩⟩
-/

end BorrowCheck.LLBCA
