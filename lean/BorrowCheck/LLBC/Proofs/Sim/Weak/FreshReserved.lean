module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.ReservedActivation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.ReservedReturn
@[expose] public section

namespace BorrowCheck.LLBCA

theorem Value.borrowId_loanSet {v : Value} {ℓ : LoanId}
    (hi : v.mutBorrowId = some ℓ) : ℓ ∈ v.loanSet := by
  rcases Value.mutBorrowId_eq_some_iff.mp hi with
    ⟨α₀, α, p₀, p, c, rfl⟩ | ⟨A, α, _, p, _, c, v, rfl⟩ |
    ⟨_, α₀, α, p, ts, β₀, β, f₀, f, rfl⟩ | ⟨A, β₀, β, f₀, f, p, ts, rfl⟩
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]

private def nestPath (cut source target : Path) : Prop :=
  (¬ cut.IsPrefix source ∧ target = shiftPath source) ∨
    ∃ Q : PathElems, source = cut ++ Q ∧ target = shiftPath (cut ++ (PathElem.loan :: Q))

private theorem nestPath_functional {cut source target target' : Path}
    (h : nestPath cut source target) (h' : nestPath cut source target') : target' = target := by
  rcases h with ⟨hn, rfl⟩ | ⟨Q, hs, rfl⟩
  · rcases h' with ⟨hn', rfl⟩ | ⟨Q, hs, rfl⟩
    · rfl
    · exact (hn (hs ▸ ⟨rfl, ⟨Q, rfl⟩⟩)).elim
  · rcases h' with ⟨hn', rfl⟩ | ⟨Q', hs', rfl⟩
    · exact (hn' (hs ▸ ⟨rfl, ⟨Q, rfl⟩⟩)).elim
    · have hQ := List.append_cancel_left (congrArg Path.projs (hs.symm.trans hs'))
      cases hQ
      rfl

theorem Env.freshReserved_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {v : Value} {p f : BC.Value} {ℓ : LoanId} {α β : Lifetime}
    {γ : Option Lifetime}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π v)
    (hfresh : ℓ ∉ Ω.loanSet) (hpc : BC.Compat D p v.toBC) (hpf : BC.Compat D p f)
    (hp : p.WellFormed D Δ.toBC) (hf : f.WellFormed D Δ.toBC)
    (hw : EnvWrite Ω π (.resLoan true ℓ α (some α) p v true β β f []) Ω') :
    (Env.consAnon (.resBorrow true ℓ α α p [] β γ f f) Ω').WeakWellFormed D Δ Γ := by
  let loan : Value := .resLoan true ℓ α (some α) p v true β β f []
  let borrow : Value := .resBorrow true ℓ α α p [] β γ f f
  have hv := hs.read hr
  have hloan : loan.WeakWellFormed D Δ := ⟨hv, hpc.symm, hpf, hp, hf, by simp⟩
  have hborrow : borrow.WeakWellFormed D Δ := ⟨hpf, hp, hf, .refl rfl, hf, by simp⟩
  have hc : BC.Compat D v.toBC loan.toBC := by
    simp only [loan, Value.toBC, latestFuture]
    exact (BC.Compat.resLoan rfl hpc (hpc.symm.trans hpf) (.refl rfl)).symm
  have hb := hw.weak_bindings hs.declsWf hs.tyVarsWf hs.bindingsWf hloan hr hc
  have hbindings : ∀ q ∈ (Env.consAnon borrow Ω').bindings, q.2.WeakWellFormed D Δ :=
    WeakOperands.bindings_cons hb hborrow
  have hforward : ∀ {ρ u}, EnvRead Ω ρ u →
      ∃ σ after, EnvRead (Env.consAnon borrow Ω') σ after ∧ nestPath π ρ σ ∧
        WeakHeads.loan u = WeakHeads.loan after ∧ WeakHeads.borrow u = WeakHeads.borrow after := by
    intro ρ u hu
    by_cases hpre : π.IsPrefix ρ
    · obtain ⟨Q, hQ⟩ := PathElems.isPrefix_exists_append hpre.2
      have he : ρ = π ++ Q := congrArg₂ Path.mk hpre.1.symm hQ
      rw [he] at hu
      obtain ⟨mid, hmid, hi⟩ := hu.split
      cases hmid.det hr
      exact ⟨shiftPath (π ++ (.loan :: Q)), u,
        consAnon_envRead_succ.mpr (hw.readback.append (.resLoan rfl rfl hi)),
        .inr ⟨Q, he, rfl⟩, rfl, rfl⟩
    · rcases (hw.reverse hr).read_cases hu with ⟨hd, ht⟩ | ⟨Q, he, hi⟩ |
        ⟨Q, he, hQ, after, ht, hwrite⟩
      · exact ⟨shiftPath ρ, u, consAnon_envRead_succ.mpr ht, .inl ⟨hpre, rfl⟩, rfl, rfl⟩
      · exact (hpre (he ▸ ⟨rfl, ⟨Q, rfl⟩⟩)).elim
      · have hread : Read after Q loan := by
          have hroot : EnvRead Ω' (ρ ++ Q) loan := he ▸ hw.readback
          obtain ⟨mid, hmid, hi⟩ := hroot.split
          cases hmid.det ht
          exact hi
        have hh := hwrite.weak_heads_ancestor hs.declsWf hs.tyVarsWf hread hQ
          (ht.weak_value hb) hc.symm
        exact ⟨shiftPath ρ, after, consAnon_envRead_succ.mpr ht, .inl ⟨hpre, rfl⟩,
          hh.1.symm, hh.2.symm⟩
  have hback : ∀ {ρ u}, EnvRead (Env.consAnon borrow Ω') ρ u →
      (ρ = ⟨0, []⟩ ∧ u = borrow) ∨ (ρ = shiftPath π ∧ u = loan) ∨
      ∃ σ before, EnvRead Ω σ before ∧ nestPath π σ ρ ∧
        WeakHeads.loan before = WeakHeads.loan u ∧ WeakHeads.borrow before = WeakHeads.borrow u := by
    intro ρ u hu
    obtain ⟨i, P⟩ := ρ
    cases i with
    | zero =>
        obtain ⟨rfl, he⟩ := OperandSafety.read_leaf_self
          (by intro e; simp [borrow, Value.childAt]) (consAnon_envRead_zero.mp hu)
        exact .inl ⟨rfl, he⟩
    | succ i =>
        have ht := consAnon_envRead_succ.mp hu
        rcases hw.read_cases ht with ⟨hd, hold⟩ | ⟨Q, he, hi⟩ |
          ⟨Q, he, hQ, before, hold, hwrite⟩
        · exact .inr (.inr ⟨⟨i, P⟩, u, hold, .inl ⟨hd.1, rfl⟩, rfl, rfl⟩)
        · cases Q with
          | nil =>
              have heu := hi.det (.base rfl rfl)
              have hnil : π ++ ([] : PathElems) = π := by
                cases π
                exact congrArg (Path.mk _) (List.append_nil _)
              have heπ : (⟨i, P⟩ : Path) = π := he.trans hnil
              exact .inr (.inl ⟨congrArg shiftPath heπ, heu⟩)
          | cons e Q =>
              obtain ⟨child, hchild, hread⟩ := Read.cons_iff.mp hi
              cases e with
              | loan =>
                  simp only [Value.childAt, Option.some.injEq] at hchild
                  subst child
                  exact .inr (.inr ⟨π ++ Q, u, hr.append hread,
                    .inr ⟨Q, rfl, congrArg shiftPath he⟩, rfl, rfl⟩)
              | var | deref | bot | cycle | field | ifThenElse =>
                  simp [Value.childAt] at hchild
        · have hread : Read before Q v := by
            have hroot : EnvRead Ω ((⟨i, P⟩ : Path) ++ Q) v := he ▸ hr
            obtain ⟨mid, hmid, hi⟩ := hroot.split
            cases hmid.det hold
            exact hi
          have hn : ¬ π.IsPrefix ⟨i, P⟩ := by
            intro hp
            have hlen := hp.2.length_le
            change π.projs.length ≤ P.length at hlen
            have he' := congrArg (fun p : Path => p.projs.length) he
            simp only [Path.append_projs, List.length_append] at he'
            exact hQ (List.length_eq_zero_iff.mp (by omega))
          exact .inr (.inr ⟨⟨i, P⟩, before, hold, .inl ⟨hn, rfl⟩,
            hwrite.weak_heads_ancestor hs.declsWf hs.tyVarsWf hread hQ (hs.read hold) hc⟩)
  have hregularBack : ∀ {ρ u}, EnvRead (Env.consAnon borrow Ω') ρ u →
      (match u with
        | .mutLoan .. | .cyclicMutLoan .. | .mutBorrow .. | .cyclicMutBorrow .. => True
        | _ => False) →
      ∃ σ before, EnvRead Ω σ before ∧ nestPath π σ ρ ∧
        WeakHeads.loan before = WeakHeads.loan u ∧ WeakHeads.borrow before = WeakHeads.borrow u := by
    intro ρ u hu ho
    rcases hback hu with ⟨he, rfl⟩ | ⟨he, rfl⟩ | ht
    · exact ho.elim
    · exact ho.elim
    · exact ht
  have hloanSA : loan.StrongAdt D := by
    apply Value.ReadProperty.of_children (fun _ _ _ _ _ _ _ _ he => by simp [loan] at he)
    intro e c h
    cases e with
    | loan =>
        simp only [loan, Value.childAt, Option.some.injEq] at h
        subst h
        exact hr.strongAdt hs.strongAdt
    | var | deref | bot | cycle | field | ifThenElse => simp [loan, Value.childAt] at h
  have hborrowSA : borrow.StrongAdt D :=
    Value.leaf_strongAdt (fun _ _ _ _ _ _ _ _ he => by simp [borrow] at he)
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
  refine ⟨hs.declsWf, hs.tyVarsWf, hbindings,
    Env.consAnon_strongAdt hborrowSA (hw.strongAdt_of_new hs.strongAdt hloanSA),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ ρ' k u u' hu hu' hi hi'
    have origin : ∀ {q r}, EnvRead (Env.consAnon borrow Ω') q r → r.loanId = some k →
        (q = shiftPath π ∧ k = ℓ) ∨ ∃ q₀ r₀, EnvRead Ω q₀ r₀ ∧ nestPath π q₀ q ∧ r₀.loanId = some k := by
      intro q r hread hid
      rcases hback hread with ⟨he, rfl⟩ | ⟨he, rfl⟩ | ⟨q₀, r₀, hr₀, hpath, hl, hb⟩
      · cases hid
      · exact .inl ⟨he, (Option.some.inj hid).symm⟩
      · exact .inr ⟨q₀, r₀, hr₀, hpath, by simpa only [WeakHeads.loan_id, hl] using hid⟩
    rcases origin hu hi with ⟨he, rfl⟩ | ⟨q, r, hq, hR, hid⟩
    · rcases origin hu' hi' with ⟨he', hk⟩ | ⟨q', r', hq', hR', hid'⟩
      · exact he'.trans he.symm
      · exact (hfresh (hq'.loanSet_subset (Value.loanId_mem_loanSet hid'))).elim
    · rcases origin hu' hi' with ⟨he', rfl⟩ | ⟨q', r', hq', hR', hid'⟩
      · exact (hfresh (hq.loanSet_subset (Value.loanId_mem_loanSet hid))).elim
      · have he := hs.loanUnique hq hq' hid hid'
        subst q'
        exact nestPath_functional hR hR'
  · intro ρ ρ' k u u' hu hu' hi hi'
    have origin : ∀ {q r}, EnvRead (Env.consAnon borrow Ω') q r → r.mutBorrowId = some k →
        (q = ⟨0, []⟩ ∧ k = ℓ) ∨ ∃ q₀ r₀, EnvRead Ω q₀ r₀ ∧ nestPath π q₀ q ∧ r₀.mutBorrowId = some k := by
      intro q r hread hid
      rcases hback hread with ⟨he, rfl⟩ | ⟨he, rfl⟩ | ⟨q₀, r₀, hr₀, hpath, hl, hb⟩
      · exact .inl ⟨he, (Option.some.inj hid).symm⟩
      · cases hid
      · exact .inr ⟨q₀, r₀, hr₀, hpath, by simpa only [WeakHeads.borrow_id, hb] using hid⟩
    rcases origin hu hi with ⟨he, rfl⟩ | ⟨q, r, hq, hR, hid⟩
    · rcases origin hu' hi' with ⟨he', hk⟩ | ⟨q', r', hq', hR', hid'⟩
      · exact he'.trans he.symm
      · exact (hfresh (hq'.loanSet_subset (Value.borrowId_loanSet hid'))).elim
    · rcases origin hu' hi' with ⟨he', rfl⟩ | ⟨q', r', hq', hR', hid'⟩
      · exact (hfresh (hq.loanSet_subset (Value.borrowId_loanSet hid))).elim
      · have he := hs.borrowUnique hq hq' hid hid'
        subst q'
        exact nestPath_functional hR hR'
  · intro ρ vis k a₀ a tf ss hu
    obtain ⟨q, r, hq, hR, hl, hb⟩ := hregularBack hu trivial
    obtain ⟨vis₀, c₀, c, tf₀, ss₀, rfl, ht⟩ := WeakHeads.mutLoan hl
    obtain ⟨q_b, b₀, b, tp₀, tp, vc, hbr, hc⟩ := hs.mlToMb hq
    obtain ⟨q_b', after, hbr', hR', hl', hb'⟩ := hforward hbr
    obtain ⟨d₀, d, tp₀', tp', vc', rfl, hp⟩ := WeakHeads.mutBorrow hb'.symm
    exact ⟨q_b', d₀, d, tp₀', tp', vc', hbr', BC.Compat.ofShapeRec (hu.weak_value hbindings).1.toL
      (hbr'.weak_value hbindings).2.2.1.toL
      (hu.weak_value hbindings).1.closed (hbr'.weak_value hbindings).2.2.1.closed (ht.symm.trans (hc.toShape.trans hp.symm))⟩
  · intro ρ k b₀ b pin tp vc hu
    obtain ⟨q, r, hq, hR, hl, hb⟩ := hregularBack hu trivial
    obtain ⟨c₀, c, pin₀, tp₀, vc₀, rfl, hp⟩ := WeakHeads.mutBorrow hb
    obtain ⟨q_l, vis, a₀, a, tf, ss, hlr, hc⟩ := hs.mbToMl hq
    obtain ⟨q_l', after, hlr', hR', hl', hb'⟩ := hforward hlr
    obtain ⟨vis', d₀, d, tf', ss', rfl, ht⟩ := WeakHeads.mutLoan hl'.symm
    exact ⟨q_l', vis', d₀, d, tf', ss', hlr', BC.Compat.ofShapeRec (hlr'.weak_value hbindings).1.toL
      (hu.weak_value hbindings).2.2.1.toL
      (hlr'.weak_value hbindings).1.closed (hu.weak_value hbindings).2.2.1.closed (ht.trans (hc.toShape.trans hp))⟩
  · intro ρ vis k A a tf ss hu
    obtain ⟨q, r, hq, hR, hl, hb⟩ := hregularBack hu trivial
    obtain ⟨vis₀, c, tf₀, ss₀, rfl, ht⟩ := WeakHeads.cyclicLoan hl
    obtain ⟨q_b, b, tp₀, tp, tc₀, tc, vc, hbr, hc⟩ := hs.cmlToCmb hq
    obtain ⟨q_b', after, hbr', hR', hl', hb'⟩ := hforward hbr
    obtain ⟨d, tp'₀, tp', tc'₀, tc', vc', rfl, hp⟩ := WeakHeads.cyclicBorrow hb'.symm
    exact ⟨q_b', d, tp'₀, tp', tc'₀, tc', vc', hbr', BC.Compat.ofShapeRec (hbr'.weak_value hbindings).2.2.1.toBC
      (hu.weak_value hbindings).1.toL
      (hbr'.weak_value hbindings).2.2.1.toBC_closed (hu.weak_value hbindings).1.closed (hp.trans (hc.toShape.trans ht))⟩
  · intro ρ k A b tp₀ tp tc₀ tc vc hu
    obtain ⟨q, r, hq, hR, hl, hb⟩ := hregularBack hu trivial
    obtain ⟨c, sp₀, sp, sc₀, sc, vc₀, rfl, hp⟩ := WeakHeads.cyclicBorrow hb
    obtain ⟨q_l, vis, a, tf, ss, hlr, hc⟩ := hs.cmbToCml hq
    obtain ⟨q_l', after, hlr', hR', hl', hb'⟩ := hforward hlr
    obtain ⟨vis', d, tf', ss', rfl, ht⟩ := WeakHeads.cyclicLoan hl'.symm
    exact ⟨q_l', vis', d, tf', ss', hlr', BC.Compat.ofShapeRec (hu.weak_value hbindings).2.2.1.toBC
      (hlr'.weak_value hbindings).1.toL
      (hu.weak_value hbindings).2.2.1.toBC_closed (hlr'.weak_value hbindings).1.closed (hp.symm.trans (hc.toShape.trans ht.symm))⟩

  · intros; rename_i hl hb
    rcases hback hl with ⟨hpath, he⟩ | ⟨hpath, he⟩ | ⟨ρ_l, vl, hl₀, hRl, he_l, hm_l⟩
    · simp only [borrow, reduceCtorEq] at he
    · dsimp only [loan] at he
      cases he
      rcases hback hb with ⟨hpath', he⟩ | ⟨hpath', he⟩ | ⟨ρ_b, vb, hb₀, hRb, he_b, hm_b⟩
      · dsimp only [borrow] at he
        cases he
        exact .refl rfl
      · simp only [loan, reduceCtorEq] at he
      · have hid : vb.mutBorrowId = some ℓ := by
          rw [WeakHeads.borrow_id, hm_b]
          rfl
        exact (hfresh (hb₀.loanSet_subset (Value.borrowId_loanSet hid))).elim
    · rcases hback hb with ⟨hpath, he⟩ | ⟨hpath, he⟩ | ⟨ρ_b, vb, hb₀, hRb, he_b, hm_b⟩
      · dsimp only [borrow] at he
        cases he
        have hid : vl.loanId = some ℓ := by
          rw [WeakHeads.loan_id, he_l]
          rfl
        exact (hfresh (hl₀.loanSet_subset (Value.loanId_mem_loanSet hid))).elim
      · simp only [loan, reduceCtorEq] at he
      · have hwl := hl.weak_value hbindings
        have hwb := hb.weak_value hbindings
        exact hs.reserved_heads hl₀ hb₀ he_l hm_b hwl.2.2.2.2.1 hwb.1 hwb.2.2.1
  · intros; rename_i hl hb
    rcases hback hl with ⟨hpath, he⟩ | ⟨hpath, he⟩ | ⟨ρ_l, vl, hl₀, hRl, he_l, hm_l⟩
    · simp only [borrow, reduceCtorEq] at he
    · simp only [loan, reduceCtorEq] at he
    · rcases hback hb with ⟨hpath, he⟩ | ⟨hpath, he⟩ | ⟨ρ_b, vb, hb₀, hRb, he_b, hm_b⟩
      · simp only [borrow, reduceCtorEq] at he
      · simp only [loan, reduceCtorEq] at he
      · have hwl := hl.weak_value hbindings
        have hwb := hb.weak_value hbindings
        exact hs.cyclic_reserved_heads hl₀ hb₀ he_l hm_b hwl.2.1 hwb.1 hwb.2.1

theorem Env.freshMutable_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {v : Value} {p : BC.Value} {ℓ : LoanId} {α : Lifetime} {β : Option Lifetime}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π v)
    (hfresh : ℓ ∉ Ω.loanSet) (hpc : BC.Compat D p v.toBC) (hp : p.WellFormed D Δ.toBC)
    (hw : EnvWrite Ω π (.mutLoan true ℓ α α p []) Ω') :
    (Env.consAnon (.mutBorrow ℓ α β p p v) Ω').WeakWellFormed D Δ Γ := by
  obtain ⟨Ωres, hres⟩ := hr.write_exists
    (new := .resLoan true ℓ α (some α) p v true α α p [])
  have hsRes := Env.freshReserved_weak (γ := β) hs hr hfresh hpc (.refl rfl) hp hp hres
  let rb : Value := .resBorrow true ℓ α α p [] α β p p
  let arl : Value := .activatedResLoan (some α) p v.toBC (some α) p (.mutLoan true ℓ α α p [])
  let arb : Value := .activatedResBorrow (some α) p β p (.mutBorrow ℓ α β p p v)
  obtain ⟨Ωarl, harl⟩ := hr.write_exists (new := arl)
  have hl : EnvRead (Env.consAnon rb Ωres) (shiftPath π)
      (.resLoan true ℓ α (some α) p v true α α p []) := consAnon_envRead_succ.mpr hres.readback
  have hb : EnvRead (Env.consAnon rb Ωres) ⟨0, []⟩ rb := .base rfl (.base rfl rfl)
  have hdisj : (shiftPath π).Disjoint ⟨0, []⟩ := by
    constructor
    · intro h
      have hi : π.pos + 1 = 0 := h.1
      omega
    · intro h
      have hi : 0 = π.pos + 1 := h.1
      omega
  have hwl : EnvWrite (Env.consAnon rb Ωres) (shiftPath π) arl (Env.consAnon rb Ωarl) := by
    simpa only [Env.consAnonList, List.length_singleton, Nat.add_comm, shiftPath] using
      (hres.replace harl).consAnonList (held := [rb])
  have hwb : EnvWrite (Env.consAnon rb Ωarl) ⟨0, []⟩ arb (Env.consAnon arb Ωarl) :=
    .base rfl (.base rfl rfl) rfl
  have hsActivated := Env.activateReserved_identity_weak hsRes hl hb hdisj
    hpc.symm hwl hwb
  have hloan : EnvRead (Env.consAnon arb Ωarl) (shiftPath π) arl :=
    consAnon_envRead_succ.mpr harl.readback
  have hwriteLoan : EnvWrite (Env.consAnon arb Ωarl) (shiftPath π) (.mutLoan true ℓ α α p [])
      (Env.consAnon arb Ω') := by
    simpa only [Env.consAnonList, List.length_singleton, Nat.add_comm, shiftPath] using
      (harl.replace hw).consAnonList (held := [arb])
  have hcLoan : BC.Compat D arl.toBC (Value.mutLoan true ℓ α α p []).toBC := by
    simp only [arl, Value.toBC, latestFuture]
    exact .resLoan rfl hpc hpc.symm (BC.Compat.mutLoan (α := some α) rfl hpc).symm
  have hsLoan := hwriteLoan.unwrap_loan_weak hsActivated hloan hcLoan
    (hsActivated.read hloan).2.1
    (by intro e; cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl) trivial
  have hborrow : EnvRead (Env.consAnon arb Ω') ⟨0, []⟩ arb := .base rfl (.base rfl rfl)
  have hwriteBorrow : EnvWrite (Env.consAnon arb Ω') ⟨0, []⟩ (.mutBorrow ℓ α β p p v)
      (Env.consAnon (.mutBorrow ℓ α β p p v) Ω') := .base rfl (.base rfl rfl) rfl
  have hcBorrow : BC.Compat D arb.toBC (Value.mutBorrow ℓ α β p p v).toBC := by
    simp only [arb, Value.toBC]
    exact .resBorrow rfl (.mutBorrow rfl rfl (.refl rfl) hpc)
  exact hwriteBorrow.unwrap_loan_weak hsLoan hborrow hcBorrow (hsLoan.read hborrow).2.1
    (by intro e; cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl) trivial

end BorrowCheck.LLBCA

end
