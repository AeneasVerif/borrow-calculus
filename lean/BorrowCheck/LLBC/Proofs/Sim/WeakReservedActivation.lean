module

public import BorrowCheck.LLBC.Proofs.Sim.WeakRuntimeMetadata
public import BorrowCheck.LLBC.Proofs.Sim.WeakFutureSequence
public import BorrowCheck.LLBC.Proofs.Sim.RawRelocation
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedActivate

@[expose] public section

namespace BorrowCheck.LLBCA

theorem identity_links (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Λ : Finset LoanId) (v : Value) : SequenceLinks D Δ Γ Λ v v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ReservedRecords.rel_refl _⟩
  · constructor
    intro Q res ℓ α₀ α tf ts hr
    exact ⟨Q, res, α, ts, hr, rfl, .refl rfl, ∅, .refl rfl⟩
  · constructor
    intro Q res ℓ α₀ α tf ts hr
    exact ⟨Q, res, α, ts, hr, rfl, .refl rfl, ∅, .refl rfl⟩
  · constructor
    intro Q ℓ α₀ α p c hr
    exact ⟨Q, α, p, c, hr, rfl, .refl rfl, .refl rfl, .refl⟩
  · exact (Subtype.refl (D := D) (Δ := Δ) (Γ := Γ) (Α := ∅) (Λ := Λ) (v := v) rfl).mutBorrowOrigins
  · exact (Subtype.refl (D := D) (Δ := Δ) (Γ := Γ) (Α := ∅) (Λ := Λ) (v := v) rfl).sharedLoanTargets
  · exact (Subtype.refl (D := D) (Δ := Δ) (Γ := Γ) (Α := ∅) (Λ := Λ) (v := v) rfl).sharedLoanOriginsOrFresh
  · constructor
    intro Q ℓ P α₀ τ₀ α τ hr
    exact ⟨Q, α, τ, hr, rfl, .refl rfl, .refl rfl⟩
  · exact (Subtype.refl (D := D) (Δ := Δ) (Γ := Γ) (Α := ∅) (Λ := Λ) (v := v) rfl).cyclicLinks

theorem Env.activateReserved_identity_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    {π_l π_b : Path} {res vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ β_l : Lifetime}
    {α_l β_b : Option Lifetime} {p_l f_l p_b f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {current : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow ℓ α₀ α_b p_b ts_b β₀ β_b f_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hcurrent : BC.Compat D current.toBC (latestFuture p_b ts_b))
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC (some β_l) (latestFuture f_l ts_l)
        (.mutLoan vis ℓ β₀ β_l f_l ts_l) else .mutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b
      (.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b current)) Ω₂) :
    Ω₂.WeakWellFormed D Δ Γ := by
  have hlinks := identity_links D Δ Γ Ω.loanSet current
  have hlwf := hs.read hloan
  have hbw := hs.read hborrow
  have hbase := (weak_latestFuture hbw.2.1 hbw.2.2.2).2
  have hcfb := hcurrent.trans (hbase.symm.trans hbw.1)
  have hcfl := hlwf.2.1.trans hlwf.2.2.1
  have hfuture : BC.Compat D f_l f_b := hcfl.symm.trans hcfb
  have hnewLoan : (Value.mutLoan vis ℓ β₀ β_l f_l ts_l).WeakWellFormed D Δ :=
    hlwf.2.2.2.2
  have hseqf := (weak_latestFuture hnewLoan.1 hnewLoan.2).2
  have hroot : (if res then Value.activatedResLoan α_l p_l current.toBC (some β_l)
      (latestFuture f_l ts_l) (.mutLoan vis ℓ β₀ β_l f_l ts_l)
      else .mutLoan vis ℓ β₀ β_l f_l ts_l).WeakWellFormed D Δ := by
    cases res with
    | false => exact hnewLoan
    | true =>
        refine ⟨?_, hnewLoan, ?_⟩
        · simpa only [Value.toBC] using hlwf.toBC
        · cases vis with
          | true => exact .refl (by simp [Value.toBC])
          | false =>
              change BC.Compat D (Value.mutLoan false ℓ β₀ β_l f_l ts_l).toBC
                (.mutLoan (some β_l) (latestFuture f_l ts_l))
              simp only [Value.toBC]
              exact (BC.Compat.mutLoan rfl (.refl rfl)).symm
  have hrootCompat : BC.Compat D
      (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).toBC
      (if res then Value.activatedResLoan α_l p_l current.toBC (some β_l)
      (latestFuture f_l ts_l) (.mutLoan vis ℓ β₀ β_l f_l ts_l)
      else .mutLoan vis ℓ β₀ β_l f_l ts_l).toBC := by
    cases res with
    | false =>
        cases vis with
        | false => exact .refl (by simp [Value.toBC])
        | true => exact .refl (by simp [Value.toBC])
    | true => exact .refl (by simp [Value.toBC])
  have hb₁ := hwLoan.weak_bindings hs.declsWf hs.tyVarsWf hs.bindingsWf hroot hloan hrootCompat
  have hnewBorrow : (Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
      (.mutBorrow ℓ β₀ β_b f_b current)).WeakWellFormed D Δ := by
    refine ⟨?_, ⟨hcfb, hlwf.1, hbw.2.2.1⟩, ?_⟩
    · simpa only [Value.toBC] using hbw.toBC
    · simp only [CompatType, Value.toBC]
      exact .mutBorrow rfl rfl (.refl rfl) hcurrent
  have hborrow₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
  have hb₂ := hwBorrow.weak_bindings hs.declsWf hs.tyVarsWf hb₁ hnewBorrow hborrow₁
    (.refl (by simp [Value.toBC]))
  have hshared : current.SharedLoanUnique := by
    intro P Q vis₀ vis₁ k a b u u' hp hq
    have he := hs.loanUnique (hloan.append (.resLoan rfl rfl hp))
      (hloan.append (.resLoan rfl rfl hq)) rfl rfl
    exact (List.cons.inj (List.append_cancel_left (congrArg Path.projs he))).2
  refine ⟨hs.declsWf, hs.tyVarsWf, hb₂,
    Env.activateReserved_loanUnique_of_unique hloan hdisj hlinks hwLoan hwBorrow hs.loanUnique hshared,
    Env.activateReserved_borrowUnique_of_unique hloan hborrow hdisj hlinks hwLoan hwBorrow hs.borrowUnique,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π visible k a₀ a future suffix hr
    rcases Env.activateReserved_mutLoan_origin hloan hlinks hwLoan hwBorrow hr with he |
      ⟨π₀, visible₀, a₁, suffix₀, ho⟩
    · cases he
      exact ⟨π_b ++ [PathElem.loan], β₀, β_b, f_b, current,
        Env.activateReserved_ownBorrow hwBorrow, hfuture⟩
    · obtain ⟨ρ, b₀, b, p, c, hb, hc⟩ := hs.mlToMb ho
      obtain ⟨ρ', b', p', c', hb', hp⟩ :=
        Env.activateReserved_mutBorrow_target hloan hborrow hdisj hlinks hwLoan hwBorrow hb
      have hpwf := (hb'.weak_value hb₂).2.2
      exact ⟨ρ', b₀, b', p', c', hb', hc.trans (hp.toCompat hs.declsWf hpwf).symm⟩
  · intro π k b₀ b p c hr
    rcases Env.activateReserved_mutBorrow_origin hloan hlinks hwLoan hwBorrow hr with he |
      ⟨π₀, b', p', c', ho, hp⟩
    · cases he
      obtain ⟨ρ, hl⟩ := Env.activateReserved_ownLoan hdisj hwLoan hwBorrow
      exact ⟨ρ, vis, β₀, β_l, f_l, ts_l, hl, hfuture⟩
    · obtain ⟨ρ, visible, a₀, a, future, suffix, hl, hc⟩ := hs.mbToMl ho
      obtain ⟨ρ', visible', a', suffix', hl'⟩ :=
        Env.activateReserved_mutLoan_target hloan hborrow hdisj hlinks hwLoan hwBorrow hl
      have hpwf := (hr.weak_value hb₂).2.2
      exact ⟨ρ', visible', a₀, a', future, suffix', hl', hc.trans (hp.toCompat hs.declsWf hpwf).symm⟩
  · intro π visible k a future suffix hr
    obtain ⟨π₀, visible₀, a₀, suffix₀, ho⟩ :=
      Env.activateReserved_cml_origin hloan hlinks hwLoan hwBorrow hr
    obtain ⟨ρ, b, p, c, body, hb, hc⟩ := hs.cmlToCmb ho
    obtain ⟨ρ', b', p', c', body', hb', ht⟩ :=
      Env.activateReserved_cmb_target hloan hborrow hdisj hlinks hwLoan hwBorrow hb
    have hwbody := (hb'.weak_value hb₂).2.2.1
    exact ⟨ρ', b', p', c', body', hb', (ht.toCompat hs.declsWf hwbody.toBC).trans hc⟩
  · intro π k b p c body hr
    obtain ⟨π₀, b₀, p₀, c₀, body₀, ho, ht⟩ :=
      Env.activateReserved_cmb_origin hloan hborrow hdisj hlinks hwLoan hwBorrow hr
    obtain ⟨ρ, visible, a, future, suffix, hl, hc⟩ := hs.cmbToCml ho
    obtain ⟨ρ', visible', a', suffix', hl'⟩ :=
      Env.activateReserved_cml_target hloan hborrow hdisj hlinks hwLoan hwBorrow hl
    have hwbody := (hr.weak_value hb₂).2.2.1
    exact ⟨ρ', visible', a', future, suffix', hl', (ht.toCompat hs.declsWf hwbody.toBC).trans hc⟩

  · intros; rename_i hl hb
    obtain ⟨ρ_l, vl, dl, hl₀, hdl, hrel_l, hne_l⟩ :=
      Env.activateReserved_reserved_origin hloan hborrow hdisj hlinks hwLoan hwBorrow
        hs.loanUnique hs.borrowUnique hl rfl
    obtain ⟨ρ_b, vb, db, hb₀, hdb, hrel_b, hne_b⟩ :=
      Env.activateReserved_reserved_origin hloan hborrow hdisj hlinks hwLoan hwBorrow
        hs.loanUnique hs.borrowUnique hb rfl
    have hheads_l := WeakHeads.reserved_transport hdl hrel_l.1
    have hheads_b := WeakHeads.reserved_transport hdb hrel_b.1
    have hwl := hl.weak_value hb₂
    have hwb := hb.weak_value hb₂
    exact hs.reserved_heads hl₀ hb₀ hheads_l.1 hheads_b.2 hwl.2.2.2.2.1 hwb.1 hwb.2.2.1
  · intros; rename_i hl hb
    obtain ⟨ρ_l, vl, dl, hl₀, hdl, hrel_l, hne_l⟩ :=
      Env.activateReserved_reserved_origin hloan hborrow hdisj hlinks hwLoan hwBorrow
        hs.loanUnique hs.borrowUnique hl rfl
    obtain ⟨ρ_b, vb, db, hb₀, hdb, hrel_b, hne_b⟩ :=
      Env.activateReserved_reserved_origin hloan hborrow hdisj hlinks hwLoan hwBorrow
        hs.loanUnique hs.borrowUnique hb rfl
    have hheads_l := WeakHeads.reserved_transport hdl hrel_l.1
    have hheads_b := WeakHeads.reserved_transport hdb hrel_b.1
    have hwl := hl.weak_value hb₂
    have hwb := hb.weak_value hb₂
    exact hs.cyclic_reserved_heads hl₀ hb₀ hheads_l.1 hheads_b.2 hwl.2.1 hwb.1 hwb.2.1

theorem Env.activateReserved_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    {π_l π_b : Path} {res vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ β_l : Lifetime}
    {α_l β_b : Option Lifetime} {p_l f_l p_b f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {current returned : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : EnvRead Ω π_b (.resBorrow ℓ α₀ α_b p_b ts_b β₀ β_b f_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hseq : subtypedValSequence D Δ Γ ∅ Ω.loanSet current (p_b :: ts_b) returned)
    (hwLoan : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l current.toBC (some β_l) (latestFuture f_l ts_l)
        (.mutLoan vis ℓ β₀ β_l f_l ts_l) else .mutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwBorrow : EnvWrite Ω₁ π_b
      (.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b returned)) Ω₂) :
    Ω₂.WeakWellFormed D Δ Γ := by
  have hwc := (hs.read hloan).1
  have hwret : returned.WeakWellFormed D Δ := by
    obtain ⟨vl, hlen, hfirst, hlast, hsubs, htos⟩ := subtypedValSequence.exists_chain hseq
    have hwalk : ∀ i (hi : i < vl.length), vl[i].WeakWellFormed D Δ := by
      intro i
      induction i with
      | zero => intro hi; rw [hfirst]; exact hwc
      | succ i ih =>
          intro hi
          exact ((hsubs i (by omega)).weak_compat hs.declsWf (ih (by omega))).1
    rw [← hlast]
    exact hwalk _ (by omega)
  have hcomp : BC.Compat D current.toBC returned.toBC :=
    BC.Compat.ofShape hwc.toBC hwret.toBC (hseq.toBC_shape hs.declsWf hwc)
  have hcurrent : BC.Compat D current.toBC (latestFuture p_b ts_b) := by
    simpa only [hseq.latest_toBC] using hcomp
  have hborrow₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
  obtain ⟨Ωpre, hpre⟩ := hborrow₁.write_exists
    (new := .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
      (.mutBorrow ℓ β₀ β_b f_b current))
  have hsp := Env.activateReserved_identity_weak hs hloan hborrow hdisj hcurrent hwLoan hpre
  have hown : ℓ ∈ Ω.loanSet := hloan.loanSet_subset (Value.loanId_mem_loanSet rfl)
  have hcids : current.loanSet ⊆ Ω.loanSet :=
    (hloan.append (.resLoan rfl rfl (.base rfl rfl))).loanSet_subset
  have hfirstCover : Ω₁.loanSet ⊆ Ω.loanSet := by
    apply hwLoan.loanSet_cover (Finset.Subset.refl _)
    cases res with
    | false => simpa [Value.loanSet, Value.loans] using hown
    | true => simpa [Value.loanSet, Value.loans] using hown
  have hcover : Ωpre.loanSet ⊆ Ω.loanSet := by
    apply hpre.loanSet_cover hfirstCover
    intro k hk
    simp only [Value.loanSet, Value.loans, List.toFinset_cons, Finset.mem_insert] at hk
    rcases hk with rfl | hk
    · exact hown
    · exact hcids hk
  have hreplace := hpre.replace hwBorrow
  have hinner : Write
      (.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b current)) [.loan, .deref] returned
      (.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b returned)) :=
    .activatedResBorrow rfl rfl rfl (.derefMutBorrow rfl rfl rfl (.base rfl rfl))
  have hread := hpre.readback.append
    (.activatedResBorrow rfl rfl (.derefMutBorrow rfl rfl (.base rfl rfl)))
  exact hseq.write_weak hcover hsp hread (EnvWrite.append hpre.readback hinner hreplace)

end BorrowCheck.LLBCA

end
