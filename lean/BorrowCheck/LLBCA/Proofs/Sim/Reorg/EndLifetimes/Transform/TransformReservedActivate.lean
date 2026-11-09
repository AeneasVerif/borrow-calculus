module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedResolve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ReservedActivation
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Read.activation_loan_payload {res vis : Bool} {α β : Option Lifetime}
    {p c f : BC.Value} {inner v : Value} {Q : PathElems}
    (hr : Read (if res then .activatedResLoan α p c β f (inner.reservedFutureView vis β)
      else inner.reservedFutureView vis β) Q v)
    (hn : v ≠ .activatedResLoan α p c β f (inner.reservedFutureView vis β))
    (hf : v ≠ .fakeMutLoan none inner) :
    ∃ R, Q = (if res then .loan :: reservedFuturePath vis β R
      else reservedFuturePath vis β R) ∧ Read inner R v :=
  hr.reservedLoanActivation_payload hn hf

private theorem Read.activation_borrow_payload {res_b : Bool} {α β : Option Lifetime}
    {p f : BC.Value} {inner v : Value} {Q : PathElems}
    (hr : Read (if res_b then .activatedResBorrow α p β f inner else inner) Q v)
    (hn : v ≠ .activatedResBorrow α p β f inner) :
    ∃ R, Q = (if res_b then .loan :: R else R) ∧ Read inner R v := by
  cases res_b with
  | false => exact ⟨Q, rfl, hr⟩
  | true =>
      rcases hr.single_child (Value.single_child_of_equations (e := .loan) (inner := inner)
          (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
        ⟨hQ, he⟩ | ⟨R, hQ, hi⟩
      · exact (hn he.symm).elim
      · exact ⟨R, hQ, hi⟩

private theorem Read.activation_leaf_value {leaf v : Value} {P : PathElems}
    (hr : Read leaf P v) (hleaf : ∀ e, leaf.childAt e = none) : P = [] ∧ v = leaf := by
  cases P with
  | nil => exact ⟨rfl, hr.det (.base rfl rfl)⟩
  | cons e P =>
      obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hr
      rw [hleaf e] at hc
      cases hc

section Disjoint

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
  {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
  {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
  {current returned : Value}
  (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
  (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
  (hdisj : Path.Disjoint π_l π_b)
  (hlinks : SequenceLinks D Δ Γ Ω.loanSet current returned)
  (hreturn : returned.toBC = latestFuture p_b ts_b)
  (hwLoan : EnvWrite Ω π_l
    (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
      (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
  (hwBorrow : EnvWrite Ω₁ π_b
    (if res_b then
      .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
    else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂)

include hwBorrow in
theorem Env.activateReserved_ownBorrow :
    EnvRead Ω₂ (π_b ++ (if res_b then [PathElem.loan] else []))
      (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned) := by
  cases res_b with
  | false =>
      change EnvRead Ω₂ ⟨π_b.pos, π_b.projs ++ []⟩ _
      rw [List.append_nil]
      exact hwBorrow.read_written
  | true => exact hwBorrow.read_written.append (.activatedResBorrow rfl rfl (.base rfl rfl))

include hwBorrow in
theorem Env.activateReserved_returned_read {R : PathElems} {v : Value}
    (hr : Read returned R v) :
    EnvRead Ω₂ (π_b ++ (if res_b then .loan :: .deref :: R else .deref :: R)) v := by
  cases res_b with
  | false => exact hwBorrow.read_written.append (.derefMutBorrow rfl rfl hr)
  | true =>
      exact hwBorrow.read_written.append
        (.activatedResBorrow rfl rfl (.derefMutBorrow rfl rfl hr))

include hdisj hwLoan hwBorrow in
theorem Env.activateReserved_ownLoan :
    ∃ π, EnvRead Ω₂ π (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) f_l ts_l) := by
  have hr := (hwBorrow.read_disjoint hdisj.symm).mpr hwLoan.read_written
  exact ⟨π_l ++ (if res then .loan :: reservedFuturePath vis β_l [] else reservedFuturePath vis β_l []),
    hr.append (Read.reservedLoanActivation (.base rfl rfl))⟩

include hloan hlinks hwLoan hwBorrow in
theorem Env.activateReserved_mutLoan_origin
    {π : Path} {visible : Bool} {k : LoanId} {a₀ a : Lifetime}
    {future : BC.Value} {suffix : List BC.Value}
    (hr : EnvRead Ω₂ π (.mutLoan visible k a₀ a future suffix)) :
    (Value.mutLoan visible k a₀ a future suffix =
      .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) f_l ts_l) ∨
      ∃ π₀ visible₀ a₁ suffix₀, EnvRead Ω π₀ (.mutLoan visible₀ k a₀ a₁ future suffix₀) := by
  rcases hwBorrow.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ | ⟨Q, hπ, hn, old, hs, hw⟩
  · rcases hwLoan.read_cases hs with ⟨hd, ho⟩ | ⟨R, hπ, ho⟩ | ⟨R, hπ, hn, old, ho, hw⟩
    · exact .inr ⟨π, visible, a, suffix, ho⟩
    · obtain ⟨S, hR, hi⟩ := ho.activation_loan_payload
        (by intro he; cases he) (by intro he; cases he)
      exact .inl (hi.activation_leaf_value (by
        intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
    · exact (hw.mutLoan_not_ancestor hn).elim
  · obtain ⟨R, hQ, hi⟩ := hs.activation_borrow_payload (by intro he; cases he)
    rcases hi.single_child (Value.single_child_of_equations (e := .deref) (inner := returned)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨hR, he⟩ | ⟨S, hR, hr⟩
    · cases he
    · obtain ⟨S₀, visible₀, a₁, suffix₀, hsource, hbranch, hle, hsub⟩ :=
        hlinks.mutLoanOrigins.read hr
      exact .inr ⟨π_l ++ (.loan :: S₀), visible₀, a₁, suffix₀,
        hloan.append (.resLoan rfl rfl hsource)⟩
  · exact (hw.mutLoan_not_ancestor hn).elim

include hloan hborrow hdisj hlinks hwLoan hwBorrow in
theorem Env.activateReserved_mutBorrow_target
    {π : Path} {k : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
    {promise₀ promise : BC.Value} {value : Value}
    (hr : EnvRead Ω π (.mutBorrow k a₀ a promise₀ promise value)) :
    ∃ π' b promise' value', EnvRead Ω₂ π' (.mutBorrow k a₀ b promise₀ promise' value') ∧
      BC.Subtype D Δ.toBC Γ ∅ promise' promise := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current)
      hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    obtain ⟨R, b, promise', value', ht, htrace, hge, htype, hsteps⟩ := hlinks.mutBorrowTargets.read hi
    exact ⟨π_b ++ (if res_b then .loan :: .deref :: R else .deref :: R), b, promise', value',
      Env.activateReserved_returned_read hwBorrow ht, htype⟩
  · obtain ⟨middle, hrMiddle⟩ := hwLoan.mutBorrowTarget_outside hr hp
    have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
    have hn : ¬ Path.IsPrefix π_b π := by
      intro hpre
      have he := (hb₁.leaf_prefix_eq hrMiddle hpre
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
      cases he
    obtain ⟨last, hrLast⟩ := hwBorrow.mutBorrowTarget_outside hrMiddle hn
    exact ⟨π, a, promise, last, hrLast, .refl rfl⟩

include hloan hborrow hdisj hlinks hwLoan hwBorrow in
theorem Env.activateReserved_pinnedMutBorrow_target
    {π : Path} {k : LoanId} {a₀ : Lifetime} {β_c : Option Lifetime}
    {promise₀ promise τ_c : BC.Value} {value : Value}
    (hr : EnvRead Ω π (.pinnedMutBorrow k a₀ β_c promise₀ promise τ_c value)) :
    ∃ π' β'_c promise' τ'_c value',
      EnvRead Ω₂ π' (.pinnedMutBorrow k a₀ β'_c promise₀ promise' τ'_c value') ∧
      BC.Subtype D Δ.toBC Γ ∅ promise' promise := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current)
      hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    obtain ⟨R, β'_c, promise', τ'_c, value', ht, _, htype⟩ := hlinks.pinnedMutBorrowTargets.read hi
    exact ⟨π_b ++ (if res_b then .loan :: .deref :: R else .deref :: R), β'_c, promise', τ'_c,
      value',
      Env.activateReserved_returned_read hwBorrow ht, htype⟩
  · obtain ⟨middle, hrMiddle⟩ := hwLoan.pinnedMutBorrowTarget_outside hr hp
    have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
    have hn : ¬ Path.IsPrefix π_b π := by
      intro hpre
      have he := (hb₁.leaf_prefix_eq hrMiddle hpre
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
      cases he
    obtain ⟨last, hrLast⟩ := hwBorrow.pinnedMutBorrowTarget_outside hrMiddle hn
    exact ⟨π, β_c, promise, τ_c, last, hrLast, .refl rfl⟩

include hloan hborrow hdisj hlinks hwLoan hwBorrow in
theorem Env.activateReserved_mlToMb (hwf : Env.WellFormed D Δ Γ Ω true)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    (hfuture : BC.Subtype D Δ.toBC Γ ∅ f_b f_l) :
    ∀ {π visible k a₀ a future suffix},
      EnvRead Ω₂ π (.mutLoan visible k a₀ a future suffix) →
      ∃ π_b b₀ b promise₀ promise value,
        (EnvRead Ω₂ π_b (.mutBorrow k b₀ b promise₀ promise value) ∨
          ∃ τ_c, EnvRead Ω₂ π_b (.pinnedMutBorrow k b₀ b promise₀ promise τ_c value)) ∧
        relatedMutb D Δ Γ a₀ b₀ future promise := by
  intro π visible k a₀ a future suffix hr
  rcases Env.activateReserved_mutLoan_origin hloan hlinks hwLoan hwBorrow hr with he |
    ⟨π₀, visible₀, a₁, suffix₀, hs⟩
  · cases he
    exact ⟨π_b ++ (if res_b then [PathElem.loan] else []), β₀, β_b, f_b_0, f_b, returned,
      Or.inl (Env.activateReserved_ownBorrow hwBorrow), rfl, hfuture⟩
  · obtain ⟨π₀b, b₀, b, promise₀, promise, value, hb, hfix, htype⟩ := hwf.mlToMb_le hcl hs
    rcases hb with hb | ⟨τ_c, hb⟩
    · obtain ⟨π', b', promise', value', ht, hbelow⟩ :=
        Env.activateReserved_mutBorrow_target hloan hborrow hdisj hlinks hwLoan hwBorrow hb
      exact ⟨π', b₀, b', promise₀, promise', value', Or.inl ht, hfix, .transRule hbelow htype⟩
    · obtain ⟨π', b', promise', τ'_c, value', ht, hbelow⟩ :=
        Env.activateReserved_pinnedMutBorrow_target hloan hborrow hdisj hlinks hwLoan hwBorrow hb
      exact ⟨π', b₀, b', promise₀, promise', value', Or.inr ⟨τ'_c, ht⟩, hfix,
        .transRule hbelow htype⟩

include hwLoan in
private theorem Env.activateReserved_midBorrow_origin
    {π : Path} {k : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
    {promise₀ promise : BC.Value} {value : Value}
    (hr : EnvRead Ω₁ π (.mutBorrow k a₀ a promise₀ promise value)) :
    ∃ old, EnvRead Ω π (.mutBorrow k a₀ a promise₀ promise old) := by
  rcases hwLoan.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ |
    ⟨Q, hπ, hn, old, hs, hw⟩
  · exact ⟨value, hs⟩
  · obtain ⟨R, hQ, hi⟩ := hs.activation_loan_payload
      (by intro he; cases he) (by intro he; cases he)
    have he := (hi.activation_leaf_value (by
      intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
    cases he
  · obtain ⟨before, rfl⟩ := hw.mutBorrow_ancestor hn
    exact ⟨before, hs⟩

include hloan hlinks hwLoan hwBorrow in
theorem Env.activateReserved_mutBorrow_origin
    {π : Path} {k : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
    {promise₀ promise : BC.Value} {value : Value}
    (hr : EnvRead Ω₂ π (.mutBorrow k a₀ a promise₀ promise value)) :
    (Value.mutBorrow k a₀ a promise₀ promise value = .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) ∨
      ∃ π₀ b promise' value₀, EnvRead Ω π₀ (.mutBorrow k a₀ b promise₀ promise' value₀) ∧
        BC.Subtype D Δ.toBC Γ ∅ promise promise' := by
  rcases hwBorrow.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ |
    ⟨Q, hπ, hn, old, hs, hw⟩
  · obtain ⟨before, ho⟩ := Env.activateReserved_midBorrow_origin hwLoan hs
    exact .inr ⟨π, a, promise, before, ho, .refl rfl⟩
  · obtain ⟨R, hQ, hi⟩ := hs.activation_borrow_payload (by intro he; cases he)
    rcases hi.single_child (Value.single_child_of_equations (e := .deref) (inner := returned)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨hR, he⟩ | ⟨S, hR, hr⟩
    · exact .inl he.symm
    · obtain ⟨S₀, b, promise', value₀, ho, htype⟩ := hlinks.mutBorrow_origin_typed hr
      exact .inr ⟨π_l ++ (.loan :: S₀), b, promise', value₀,
        hloan.append (.resLoan rfl rfl ho), htype⟩
  · obtain ⟨before, rfl⟩ := hw.mutBorrow_ancestor hn
    obtain ⟨original, ho⟩ := Env.activateReserved_midBorrow_origin hwLoan hs
    exact .inr ⟨π, a, promise, original, ho, .refl rfl⟩

include hloan hborrow hdisj hlinks hwLoan hwBorrow in
theorem Env.activateReserved_mutLoan_target
    {π : Path} {visible : Bool} {k : LoanId} {a₀ a : Lifetime}
    {future : BC.Value} {suffix : List BC.Value}
    (hr : EnvRead Ω π (.mutLoan visible k a₀ a future suffix)) :
    ∃ π' visible' a' suffix', EnvRead Ω₂ π' (.mutLoan visible' k a₀ a' future suffix') := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current)
      hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    obtain ⟨R, visible', a', suffix', ht, hbranch, hle, hsub⟩ := hlinks.mutLoanTargets.read hi
    exact ⟨π_b ++ (if res_b then .loan :: .deref :: R else .deref :: R), visible', a', suffix',
      Env.activateReserved_returned_read hwBorrow ht⟩
  · have hback : ¬ Path.IsPrefix π π_l := by
      intro hpre
      have he := (hr.leaf_prefix_eq hloan hpre
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
      cases he
    have hm := (hwLoan.read_disjoint ⟨hp, hback⟩).mpr hr
    have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
    have hn : ¬ Path.IsPrefix π_b π := by
      intro hpre
      have he := (hb₁.leaf_prefix_eq hm hpre
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
      cases he
    have hn' : ¬ Path.IsPrefix π π_b := by
      intro hpre
      have he := (hm.leaf_prefix_eq hb₁ hpre
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
      cases he
    exact ⟨π, visible, a, suffix, (hwBorrow.read_disjoint ⟨hn, hn'⟩).mpr hm⟩

include hloan hborrow hdisj hlinks hwLoan hwBorrow in
theorem Env.activateReserved_mbToMl (hwf : Env.WellFormed D Δ Γ Ω true)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    (hfuture : BC.Subtype D Δ.toBC Γ ∅ f_b f_l) :
    ∀ {π k b₀ b promise₀ promise value}, EnvRead Ω₂ π (.mutBorrow k b₀ b promise₀ promise value) →
      ∃ π' visible a₀ a future suffix, EnvRead Ω₂ π' (.mutLoan visible k a₀ a future suffix) ∧
        relatedMutb D Δ Γ a₀ b₀ future promise := by
  intro π k b₀ b promise₀ promise value hr
  rcases Env.activateReserved_mutBorrow_origin hloan hlinks hwLoan hwBorrow hr with he |
    ⟨π₀, b', promise', value', hs, htype⟩
  · cases he
    obtain ⟨π', ht⟩ := Env.activateReserved_ownLoan hdisj hwLoan hwBorrow
    exact ⟨π', vis && β_l.isSome, β₀, β_l.getD β₀, f_l, ts_l, ht, rfl, hfuture⟩
  · obtain ⟨π₀l, visible, a₀, a, future, suffix, hl, hfix, hbelow⟩ := hwf.mbToMl_le hcl hs
    obtain ⟨π', visible', a', suffix', ht⟩ :=
      Env.activateReserved_mutLoan_target hloan hborrow hdisj hlinks hwLoan hwBorrow hl
    exact ⟨π', visible', a₀, a', future, suffix', ht, hfix, .transRule htype hbelow⟩

include hloan hlinks hwLoan hwBorrow in
theorem Env.activateReserved_cml_origin
    {π : Path} {visible : Bool} {k : LoanId} {a : Option Lifetime}
    {future : BC.Value} {suffix : List BC.Value}
    (hr : EnvRead Ω₂ π (.cyclicMutLoan visible k Α_c a future suffix)) :
    ∃ π₀ visible₀ a₀ suffix₀, EnvRead Ω π₀ (.cyclicMutLoan visible₀ k Α_c a₀ future suffix₀) := by
  rcases hwBorrow.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ | ⟨Q, hπ, hn, old, hs, hw⟩
  · rcases hwLoan.read_cases hs with ⟨hd, ho⟩ | ⟨R, hπ, ho⟩ | ⟨R, hπ, hn, old, ho, hw⟩
    · exact ⟨π, visible, a, suffix, ho⟩
    · obtain ⟨S, hR, hi⟩ := ho.activation_loan_payload
        (by intro he; cases he) (by intro he; cases he)
      have he := (hi.activation_leaf_value (by
        intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
      cases he
    · exact (hw.cyclicMutLoan_not_ancestor hn).elim
  · obtain ⟨R, hQ, hi⟩ := hs.activation_borrow_payload (by intro he; cases he)
    rcases hi.single_child (Value.single_child_of_equations (e := .deref) (inner := returned)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨hR, he⟩ | ⟨S, hR, hr⟩
    · cases he
    · obtain ⟨S₀, visible₀, a₀, suffix₀, ho, htrace⟩ := hlinks.cyclicLinks.loanOrigin hr
      exact ⟨π_l ++ (.loan :: S₀), visible₀, a₀, suffix₀, hloan.append (.resLoan rfl rfl ho)⟩
  · exact (hw.cyclicMutLoan_not_ancestor hn).elim

include hloan hborrow hdisj hlinks hwLoan hwBorrow in
theorem Env.activateReserved_cml_target
    {π : Path} {visible : Bool} {k : LoanId} {a : Option Lifetime}
    {future : BC.Value} {suffix : List BC.Value}
    (hr : EnvRead Ω π (.cyclicMutLoan visible k Α_c a future suffix)) :
    ∃ π' visible' a' suffix', EnvRead Ω₂ π' (.cyclicMutLoan visible' k Α_c a' future suffix') := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current)
      hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    obtain ⟨R, visible', a', suffix', ht, htrace⟩ := hlinks.cyclicLinks.loanTarget hi
    exact ⟨π_b ++ (if res_b then .loan :: .deref :: R else .deref :: R), visible', a', suffix',
      Env.activateReserved_returned_read hwBorrow ht⟩
  · have hback : ¬ Path.IsPrefix π π_l := by
      intro hpre
      have he := (hr.leaf_prefix_eq hloan hpre
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
      cases he
    have hm := (hwLoan.read_disjoint ⟨hp, hback⟩).mpr hr
    have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
    have hn : ¬ Path.IsPrefix π_b π := by
      intro hpre
      have he := (hb₁.leaf_prefix_eq hm hpre
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
      cases he
    have hn' : ¬ Path.IsPrefix π π_b := by
      intro hpre
      have he := (hm.leaf_prefix_eq hb₁ hpre
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
      cases he
    exact ⟨π, visible, a, suffix, (hwBorrow.read_disjoint ⟨hn, hn'⟩).mpr hm⟩

private theorem activation_loan_toBC :
    (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
      (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l).toBC =
      (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).toBC := by
  cases res with
  | false =>
      cases vis with
      | false => simp only [Bool.false_eq_true, if_false, Value.toBC, Value.activationMutLoan_toBC]
      | true => simp only [Bool.false_eq_true, if_false, Value.toBC, Value.activationMutLoan_toBC, if_true]
  | true => simp only [if_true, Value.toBC]

include hreturn in
private theorem activation_borrow_toBC :
    (if res_b then
      Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
    else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned).toBC =
      (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).toBC := by
  cases res_b with
  | false => simpa only [Bool.false_eq_true, ↓reduceIte, Value.toBC] using congrArg (BC.Value.mutBorrow β_b f_b) hreturn
  | true => simp only [↓reduceIte, Value.toBC]; rfl

include hloan hwLoan in
private theorem Env.activateReserved_mid_annotationsWf
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) : Ω₁.AnnotationsWf D Δ.toBC := by
  have hlw := hloan.weak_value hΩw
  have hts : ∀ τ ∈ ts_l, BC.Value.WellFormed D Δ.toBC τ := fun τ hτ => (hlw.2.2.2.2.2 τ hτ).1
  have hml : (Value.activationMutLoan vis ℓ β₀ β_l f_l ts_l).AnnotationsWf D Δ.toBC := by
    unfold Value.activationMutLoan Value.reservedFutureView
    split
    · simp only [Value.AnnotationsWf]
      exact ⟨hlw.2.2.2.2.1, hts⟩
    · simp only [Value.AnnotationsWf]
      exact ⟨hlw.2.2.2.2.1, hts⟩
  have hlf : (latestFuture f_l ts_l).WellFormed D Δ.toBC := by
    rcases List.mem_cons.mp (latestFuture_mem f_l ts_l) with h | h
    · rw [h]
      exact hlw.2.2.2.2.1
    · exact hts _ h
  have hΩa : Ω.AnnotationsWf D Δ.toBC := Env.AnnotationsWf.of_weak hΩw
  have hrep : (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
      (.activationMutLoan vis ℓ β₀ β_l f_l ts_l)
      else .activationMutLoan vis ℓ β₀ β_l f_l ts_l).AnnotationsWf D Δ.toBC := by
    cases res with
    | false => exact hml
    | true =>
        simp only [if_true]
        simp only [Value.AnnotationsWf]
        exact ⟨hlw.2.2.2.1, hlw.1.toBCWF, hlf, hml⟩
  intro π v hr
  exact hΩa.envWrite hrep hwLoan hr

include hloan hwLoan in
private theorem Env.activateReserved_midCmb_origin
    {π : Path} {k : LoanId} {a : Option Lifetime} {promise₀ promise stored₀ stored : BC.Value} {value : Value}
    (hr : EnvRead Ω₁ π (.cyclicMutBorrow k Α_c a promise₀ promise stored₀ stored value))
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) :
    ∃ old, EnvRead Ω π (.cyclicMutBorrow k Α_c a promise₀ promise stored₀ stored old) ∧
      BC.Subtype D Δ.toBC Γ ∅ value.toBC old.toBC := by
  rcases hwLoan.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ |
    ⟨Q, hπ, hn, old, hs, hw⟩
  · exact ⟨value, hs, .refl rfl⟩
  · obtain ⟨R, hQ, hi⟩ := hs.activation_loan_payload
      (by intro he; cases he) (by intro he; cases he)
    have he := (hi.activation_leaf_value (by
      intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
    cases he
  · have hi := EnvRead.inside_from_prefix hs hloan hπ
    obtain ⟨before, rfl, htype⟩ := hw.cmb_source_typed hn hi (.refl activation_loan_toBC) ((Env.AnnotationsWf.of_weak hΩw) hs)
    exact ⟨before, hs, htype⟩

include hloan hborrow hdisj hlinks hreturn hwLoan hwBorrow in
theorem Env.activateReserved_cmb_origin
    {π : Path} {k : LoanId} {a : Option Lifetime} {promise₀ promise stored₀ stored : BC.Value} {value : Value}
    (hr : EnvRead Ω₂ π (.cyclicMutBorrow k Α_c a promise₀ promise stored₀ stored value))
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) :
    ∃ π₀ a₀ p₀₀ p₀ s₀₀ s₀ value₀,
      EnvRead Ω π₀ (.cyclicMutBorrow k Α_c a₀ p₀₀ p₀ s₀₀ s₀ value₀) ∧
        BC.Subtype D Δ.toBC Γ ∅ value.toBC value₀.toBC := by
  have hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC := Env.activateReserved_mid_annotationsWf hloan hwLoan hΩw
  rcases hwBorrow.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ |
    ⟨Q, hπ, hn, old, hs, hw⟩
  · obtain ⟨before, ho, htype⟩ := Env.activateReserved_midCmb_origin hloan hwLoan hs hΩw
    exact ⟨π, a, promise₀, promise, stored₀, stored, before, ho, htype⟩
  · obtain ⟨R, hQ, hi⟩ := hs.activation_borrow_payload (by intro he; cases he)
    rcases hi.single_child (Value.single_child_of_equations (e := .deref) (inner := returned)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨hR, he⟩ | ⟨S, hR, hr⟩
    · cases he
    · obtain ⟨S₀, a₀, p₀₀, p₀, s₀₀, s₀, ho, htrace⟩ := hlinks.cyclicLinks.borrowOrigin hr
      exact ⟨π_l ++ (.loan :: S₀), a₀, p₀₀, p₀, s₀₀, s₀, value,
        hloan.append (.resLoan rfl rfl ho), .refl rfl⟩
  · have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
    have hi := EnvRead.inside_from_prefix hs hb₁ hπ
    obtain ⟨before, rfl, htype⟩ := hw.cmb_source_typed hn hi (.refl (activation_borrow_toBC hreturn))
      (hΩ₁a hs)
    obtain ⟨original, ho, htype₀⟩ := Env.activateReserved_midCmb_origin hloan hwLoan hs hΩw
    exact ⟨π, a, promise₀, promise, stored₀, stored, original, ho, .transRule htype htype₀⟩

include hloan hborrow hdisj hlinks hreturn hwLoan hwBorrow in
theorem Env.activateReserved_cmb_target
    {π : Path} {k : LoanId} {a : Option Lifetime} {promise₀ promise stored₀ stored : BC.Value} {value : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow k Α_c a promise₀ promise stored₀ stored value))
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) :
    ∃ π' a' p'₀ p' s'₀ s' value',
      EnvRead Ω₂ π' (.cyclicMutBorrow k Α_c a' p'₀ p' s'₀ s' value') ∧
        BC.Subtype D Δ.toBC Γ ∅ value'.toBC value.toBC := by
  have hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC := Env.activateReserved_mid_annotationsWf hloan hwLoan hΩw
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current)
      hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    obtain ⟨R, a', p'₀, p', s'₀, s', ht, htrace⟩ := hlinks.cyclicLinks.borrowTarget hi
    exact ⟨π_b ++ (if res_b then .loan :: .deref :: R else .deref :: R), a', p'₀, p', s'₀, s', value,
      Env.activateReserved_returned_read hwBorrow ht,
      .refl rfl⟩
  · obtain ⟨middle, hm, htype₀⟩ := hwLoan.cmb_target_outside (.refl activation_loan_toBC) hloan hr hp
      (Env.AnnotationsWf.of_weak hΩw)
    have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
    have hn : ¬ Path.IsPrefix π_b π := by
      intro hpre
      have he := (hb₁.leaf_prefix_eq hm hpre
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
      cases he
    obtain ⟨last, ht, htype⟩ := hwBorrow.cmb_target_outside (.refl (activation_borrow_toBC hreturn)) hb₁ hm hn
      hΩ₁a
    exact ⟨π, a, promise₀, promise, stored₀, stored, last, ht, .transRule htype htype₀⟩

include hloan hborrow hdisj hlinks hreturn hwLoan hwBorrow in
theorem Env.activateReserved_cmlToCmb (hwf : Env.WellFormed D Δ Γ Ω true)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ) :
    ∀ {π visible k a future suffix Α_c}, EnvRead Ω₂ π (.cyclicMutLoan visible k Α_c a future suffix) →
      ∃ π' b promise₀ promise stored₀ stored value,
        EnvRead Ω₂ π' (.cyclicMutBorrow k Α_c b promise₀ promise stored₀ stored value) ∧
        HasType D Δ Γ ∅ value future := by
  intro π visible k a future suffix A hr
  obtain ⟨π₀, visible₀, a₀, suffix₀, hs⟩ :=
    Env.activateReserved_cml_origin hloan hlinks hwLoan hwBorrow hr
  obtain ⟨π₀b, b, promise₀, promise, stored₀, stored, value, hb, htype⟩ := hwf.cmlToCmb_le hcl hs
  obtain ⟨π', b', p'₀, p', s'₀, s', value', ht, hbelow⟩ :=
    Env.activateReserved_cmb_target hloan hborrow hdisj hlinks hreturn hwLoan hwBorrow hb
      (fun q hq => (hwf.bindingsWf q hq).weak hwf.declsWf)
  exact ⟨π', b', p'₀, p', s'₀, s', value', ht, .transRule hbelow htype⟩

include hloan hborrow hdisj hlinks hreturn hwLoan hwBorrow in
theorem Env.activateReserved_cmbToCml (hwf : Env.WellFormed D Δ Γ Ω true)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ) :
    ∀ {π k b promise₀ promise stored₀ stored value Α_c},
      EnvRead Ω₂ π (.cyclicMutBorrow k Α_c b promise₀ promise stored₀ stored value) →
      ∃ π' visible a future suffix, EnvRead Ω₂ π' (.cyclicMutLoan visible k Α_c a future suffix) ∧
        HasType D Δ Γ ∅ value future := by
  intro π k b promise₀ promise stored₀ stored value A hr
  obtain ⟨π₀, b₀, p₀₀, p₀, s₀₀, s₀, value₀, hs, hbelow⟩ :=
    Env.activateReserved_cmb_origin hloan hborrow hdisj hlinks hreturn hwLoan hwBorrow hr
      (fun q hq => (hwf.bindingsWf q hq).weak hwf.declsWf)
  obtain ⟨π₀l, visible, a, future, suffix, hl, htype⟩ := hwf.cmbToCml_le hcl hs
  obtain ⟨π', visible', a', suffix', ht⟩ :=
    Env.activateReserved_cml_target hloan hborrow hdisj hlinks hwLoan hwBorrow hl
  exact ⟨π', visible', a', future, suffix', ht, .transRule hbelow htype⟩

private theorem Option.activation_types_origin {a : Option ReservedDescriptor} {d : ReservedDescriptor}
    (h : Option.Rel (ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ) a (some d)) :
    ∃ d₀, a = some d₀ ∧ ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ d₀ d := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

include hloan hwLoan in
private theorem Env.activateReserved_midReserved_origin
    {π : Path} {value : Value} {d : ReservedDescriptor}
    (hr : EnvRead Ω₁ π value) (hd : value.reservedDescriptor = some d)
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) :
    ∃ old d₀, EnvRead Ω π old ∧ old.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ d₀ d := by
  rcases hwLoan.read_cases hr with ⟨hdisj, hs⟩ | ⟨Q, hπ, hs⟩ |
    ⟨Q, hπ, hn, old, hs, hw⟩
  · exact ⟨value, d, hs, hd, ReservedDescriptor.RelR.of_rel Value.HasTypeTransport.refl (.refl d)⟩
  · have hv : value ≠ .activatedResLoan α_l p_l current.toBC β_l
        (latestFuture f_l ts_l) (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) := by
      intro he
      subst value
      cases hd
    obtain ⟨R, hQ, hi⟩ := hs.activation_loan_payload hv (by intro he; subst value; cases hd)
    have he := (hi.activation_leaf_value (by
      intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
    subst value
    cases hd
  · have hi := EnvRead.inside_from_prefix hs hloan hπ
    have hrel := hw.reserved_types_transport (D := D) (Δ := Δ) (Γ := Γ)
      (.refl activation_loan_toBC) hi hn ((Env.AnnotationsWf.of_weak hΩw) hs)
    rw [hd] at hrel
    obtain ⟨d₀, hd₀, hrel⟩ := Option.activation_types_origin hrel
    exact ⟨old, d₀, hs, hd₀, hrel⟩

include hloan hborrow in
private theorem Env.activateReserved_ne_consumed
    (hloanUnique : ∀ {π π' : Path} {k : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.loanId = some k → v'.loanId = some k → π' = π)
    (hborrowUnique : ∀ {π π' : Path} {k : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.mutBorrowId = some k → v'.mutBorrowId = some k → π' = π)
    {π : Path} {value : Value} {d : ReservedDescriptor}
    (hr : EnvRead Ω π value) (hd : value.reservedDescriptor = some d)
    (hnl : π ≠ π_l) (hnb : π ≠ π_b) : d.loan ≠ ℓ := by
  intro he
  rcases Value.reservedDescriptor_owner hd with hi | hi
  · rw [he] at hi
    exact hnl (hloanUnique hloan hr rfl hi)
  · rw [he] at hi
    exact hnb (hborrowUnique hborrow hr rfl hi)

include hloan hborrow hdisj hlinks hreturn hwLoan hwBorrow in
theorem Env.activateReserved_reserved_origin
    (hloanUnique : ∀ {π π' : Path} {k : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.loanId = some k → v'.loanId = some k → π' = π)
    (hborrowUnique : ∀ {π π' : Path} {k : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.mutBorrowId = some k → v'.mutBorrowId = some k → π' = π)
    {π : Path} {value : Value} {d : ReservedDescriptor}
    (hr : EnvRead Ω₂ π value) (hd : value.reservedDescriptor = some d)
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) :
    ∃ π₀ value₀ d₀, EnvRead Ω π₀ value₀ ∧ value₀.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ d₀ d ∧ d₀.loan ≠ ℓ := by
  have hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC := Env.activateReserved_mid_annotationsWf hloan hwLoan hΩw
  have hl₂ := (hwBorrow.read_disjoint hdisj.symm).mpr hwLoan.read_written
  have hnl : π ≠ π_l := by
    intro he
    subst π
    have he := hr.det hl₂
    subst value
    cases res with
    | false =>
        by_cases hwrap : (vis && β_l.isNone) = true
        · simp [Value.activationMutLoan, Value.reservedFutureView, hwrap,
            Value.reservedDescriptor] at hd
        · simp [Value.activationMutLoan, Value.reservedFutureView, hwrap,
            Value.reservedDescriptor] at hd
    | true => cases hd
  have hnb : π ≠ π_b := by
    intro he
    subst π
    have he := hr.det hwBorrow.read_written
    subst value
    cases res_b with
    | false => cases hd
    | true => cases hd
  rcases hwBorrow.read_cases hr with ⟨hdisj', hs⟩ | ⟨Q, hπ, hs⟩ |
    ⟨Q, hπ, hn, old, hs, hw⟩
  · obtain ⟨before, d₀, ho, hd₀, hrel⟩ := Env.activateReserved_midReserved_origin hloan hwLoan hs hd hΩw
    exact ⟨π, before, d₀, ho, hd₀, hrel,
      Env.activateReserved_ne_consumed hloan hborrow hloanUnique hborrowUnique ho hd₀ hnl hnb⟩
  · have hv : value ≠ .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned) := by
      intro he
      subst value
      cases hd
    obtain ⟨R, hQ, hi⟩ := hs.activation_borrow_payload hv
    rcases hi.single_child (Value.single_child_of_equations (e := .deref) (inner := returned)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨hR, he⟩ | ⟨S, hR, hr⟩
    · subst value
      cases hd
    · obtain ⟨S₀, before, d₀, ho, hd₀, hrel, htrace⟩ :=
        Value.reservedRecords_origin hlinks.reservedRecords hr hd
      have hs₀ := hloan.append (.resLoan rfl rfl ho)
      have hnl₀ : π_l ++ (.loan :: S₀) ≠ π_l := by
        intro he
        have hlen : (π_l.projs ++ (.loan :: S₀)).length = π_l.projs.length :=
          congrArg (fun p : Path => p.projs.length) he
        simp only [List.length_append, List.length_cons] at hlen
        omega
      have hnb₀ : π_l ++ (.loan :: S₀) ≠ π_b := by
        intro he
        have hp : Path.IsPrefix π_l (π_l ++ (.loan :: S₀)) := ⟨rfl, ⟨_, rfl⟩⟩
        rw [he] at hp
        exact hdisj.1 hp
      exact ⟨_, before, d₀, hs₀, hd₀,
        ReservedDescriptor.RelR.of_rel Value.HasTypeTransport.refl hrel,
        Env.activateReserved_ne_consumed hloan hborrow hloanUnique hborrowUnique hs₀ hd₀ hnl₀ hnb₀⟩
  · have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
    have hi := EnvRead.inside_from_prefix hs hb₁ hπ
    have hrel := hw.reserved_types_transport (D := D) (Δ := Δ) (Γ := Γ)
      (.refl (activation_borrow_toBC hreturn)) hi hn (hΩ₁a hs)
    rw [hd] at hrel
    obtain ⟨d₁, hd₁, hrel₁⟩ := Option.activation_types_origin hrel
    obtain ⟨before, d₀, ho, hd₀, hrel₀⟩ :=
      Env.activateReserved_midReserved_origin hloan hwLoan hs hd₁ hΩw
    exact ⟨π, before, d₀, ho, hd₀, hrel₀.trans_types hrel₁,
      Env.activateReserved_ne_consumed hloan hborrow hloanUnique hborrowUnique ho hd₀ hnl hnb⟩

include hloan hborrow hdisj hlinks hreturn hwLoan hwBorrow in
theorem Env.activateReserved_reserved_target
    {π : Path} {value : Value} {d : ReservedDescriptor}
    (hr : EnvRead Ω π value) (hd : value.reservedDescriptor = some d) (hne : d.loan ≠ ℓ)
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) :
    ∃ π' value' d', EnvRead Ω₂ π' value' ∧ value'.reservedDescriptor = some d' ∧
      ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ d d' := by
  have hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC := Env.activateReserved_mid_annotationsWf hloan hwLoan hΩw
  by_cases hp : Path.IsPrefix π_l π
  · have hv : value ≠ .resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l := by
      intro he
      subst value
      cases hd
      exact hne rfl
    obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current)
      hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hv
    obtain ⟨R, value', d', ht, hd', hrel, htrace⟩ :=
      Value.reservedRecords_target hlinks.reservedRecords hi hd
    exact ⟨π_b ++ (if res_b then .loan :: .deref :: R else .deref :: R), value', d',
      Env.activateReserved_returned_read hwBorrow ht,
      hd', ReservedDescriptor.RelR.of_rel Value.HasTypeTransport.refl hrel⟩
  · obtain ⟨middle, d₁, hm, hd₁, hrel₁⟩ :=
      hwLoan.reserved_target_outside (.refl activation_loan_toBC) hloan hr hd hp (Env.AnnotationsWf.of_weak hΩw)
    have hid : d.loan = d₁.loan := congrArg (fun key => key.2.1) hrel₁.1
    have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
    have hn : ¬ Path.IsPrefix π_b π := by
      intro hpre
      have he := (hb₁.leaf_prefix_eq hm hpre
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
      subst middle
      cases hd₁
      exact hne hid
    obtain ⟨last, d', ht, hd', hrel⟩ :=
      hwBorrow.reserved_target_outside (.refl (activation_borrow_toBC hreturn)) hb₁ hm hd₁ hn hΩ₁a
    exact ⟨π, last, d', ht, hd', hrel₁.trans_types hrel⟩

include hloan hborrow hdisj hlinks hreturn hwLoan hwBorrow in
theorem Env.activateReserved_reservedPairs (hwf : Env.WellFormed D Δ Γ Ω true)
    (hcl : Env.hctx Γ Ω = Γ) :
    Ω₂.ReservedPairs D Δ Γ := by
  have hpairs := hwf.reservedPairs_hctx
  simp only [hcl] at hpairs
  apply hpairs.transport_except (consumed := ℓ)
  · intro π value d hr hd
    obtain ⟨π₀, before, d₀, ho, hd₀, hrel, hn⟩ :=
      Env.activateReserved_reserved_origin hloan hborrow hdisj hlinks hreturn hwLoan hwBorrow
        hwf.loanUnique hwf.borrowUnique hr hd
      (fun q hq => (hwf.bindingsWf q hq).weak hwf.declsWf)
    exact ⟨π₀, before, d₀, ho, hd₀, hrel⟩
  · intro π value d hr hd hn
    exact Env.activateReserved_reserved_target hloan hborrow hdisj hlinks hreturn hwLoan hwBorrow hr hd hn
      (fun q hq => (hwf.bindingsWf q hq).weak hwf.declsWf)
  · intro π value d hr hd
    obtain ⟨π₀, before, d₀, ho, hd₀, hrel, hn⟩ :=
      Env.activateReserved_reserved_origin hloan hborrow hdisj hlinks hreturn hwLoan hwBorrow
        hwf.loanUnique hwf.borrowUnique hr hd
      (fun q hq => (hwf.bindingsWf q hq).weak hwf.declsWf)
    have hid : d₀.loan = d.loan := congrArg (fun key => key.2.1) hrel.1
    exact fun he => hn (hid.trans he)

include hwLoan in
private theorem Env.activateReserved_midOwnedBorrow_origin
    {π : Path} {value : Value} {k : LoanId}
    (hr : EnvRead Ω₁ π value) (hid : value.mutBorrowId = some k) :
    ∃ before, EnvRead Ω π before ∧ before.mutBorrowId = some k ∧ ¬ Path.IsPrefix π_l π := by
  rcases hwLoan.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ |
    ⟨Q, hπ, hn, old, hs, hw⟩
  · exact ⟨value, hs, hid, hd.1⟩
  · have hv : value ≠ .activatedResLoan α_l p_l current.toBC β_l
        (latestFuture f_l ts_l) (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) := by
      intro he
      subst value
      cases hid
    obtain ⟨R, hQ, hi⟩ := hs.activation_loan_payload hv (by intro he; subst value; cases hid)
    have he := (hi.activation_leaf_value (by
      intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
    subst value
    cases hid
  · refine ⟨old, hs, (hw.ownedBorrowId_eq_of_nonempty hn).trans hid, ?_⟩
    intro hp
    have hlen := hp.2.length_le
    have he : π_l.projs.length = (π.projs ++ Q).length := congrArg (fun p : Path => p.projs.length) hπ
    simp only [List.length_append] at he
    have hQ : Q.length = 0 := by omega
    exact hn (List.length_eq_zero_iff.mp hQ)

include hwLoan hwBorrow in
private theorem Env.activateReserved_borrow_cases
    {π : Path} {value : Value} {k : LoanId}
    (hr : EnvRead Ω₂ π value) (hid : value.mutBorrowId = some k) :
    (π = π_b ++ (if res_b then [PathElem.loan] else []) ∧ k = ℓ) ∨
    (∃ before, EnvRead Ω π before ∧ before.mutBorrowId = some k ∧ ¬ Path.IsPrefix π_l π) ∨
    ∃ Q, π = π_b ++ (if res_b then .loan :: .deref :: Q else .deref :: Q) ∧ Read returned Q value := by
  rcases hwBorrow.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ |
    ⟨Q, hπ, hn, old, hs, hw⟩
  · exact .inr (.inl (Env.activateReserved_midOwnedBorrow_origin hwLoan hs hid))
  · have hv : value ≠ .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned) := by
      intro he
      subst value
      cases hid
    obtain ⟨R, hQ, hi⟩ := hs.activation_borrow_payload hv
    rcases hi.single_child (Value.single_child_of_equations (e := .deref) (inner := returned)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨rfl, he⟩ | ⟨S, hR, hr⟩
    · subst value
      exact .inl ⟨by rw [hπ, hQ], (Option.some.inj hid).symm⟩
    · exact .inr (.inr ⟨S, by rw [hπ, hQ, hR], hr⟩)
  · exact .inr (.inl (Env.activateReserved_midOwnedBorrow_origin hwLoan hs
      ((hw.ownedBorrowId_eq_of_nonempty hn).trans hid)))

include hloan hborrow hdisj hlinks hwLoan hwBorrow in
theorem Env.activateReserved_borrowUnique_of_unique
    (huniq : ∀ {π π' k value value'}, EnvRead Ω π value → EnvRead Ω π' value' →
      value.mutBorrowId = some k → value'.mutBorrowId = some k → π' = π) :
    ∀ {π π' k value value'}, EnvRead Ω₂ π value → EnvRead Ω₂ π' value' →
      value.mutBorrowId = some k → value'.mutBorrowId = some k → π' = π := by
  have hnoOwn : ∀ {Q value}, Read returned Q value → value.mutBorrowId = some ℓ → False := by
    intro Q value hr hi
    obtain ⟨Q₀, before, hs, hid, htrace⟩ := hlinks.ownedBorrow_origin hr hi
    have he := huniq hborrow (hloan.append (.resLoan rfl rfl hs)) rfl hid
    change π_l ++ (.loan :: Q₀) = π_b at he
    have hp : Path.IsPrefix π_l (π_l ++ (.loan :: Q₀)) := ⟨rfl, ⟨_, rfl⟩⟩
    rw [he] at hp
    exact hdisj.1 hp
  have hown : ∀ {π value}, EnvRead Ω₂ π value → value.mutBorrowId = some ℓ →
      π = π_b ++ (if res_b then [PathElem.loan] else []) := by
    intro π value hr hi
    rcases Env.activateReserved_borrow_cases hwLoan hwBorrow hr hi with
      ⟨he, hk⟩ | ⟨before, hs, hid, hn⟩ | ⟨Q, he, hr⟩
    · exact he
    · have he := huniq hborrow hs rfl hid
      subst π
      have hv := hr.det hwBorrow.read_written
      subst value
      cases res_b with
      | false =>
          change π_b = ⟨π_b.pos, π_b.projs ++ []⟩
          rw [List.append_nil]
      | true => cases hi
    · exact (hnoOwn hr hi).elim
  intro π π' k value value' hr hr' hi hi'
  by_cases hk : k = ℓ
  · subst k
    exact (hown hr' hi').trans (hown hr hi).symm
  have hcases : ∀ {π value}, EnvRead Ω₂ π value → value.mutBorrowId = some k →
      (∃ before, EnvRead Ω π before ∧ before.mutBorrowId = some k ∧ ¬ Path.IsPrefix π_l π) ∨
      ∃ Q, π = π_b ++ (if res_b then .loan :: .deref :: Q else .deref :: Q) ∧ Read returned Q value := by
    intro π value hr hi
    rcases Env.activateReserved_borrow_cases hwLoan hwBorrow hr hi with ⟨he, hid⟩ | hs | hs
    · exact (hk hid).elim
    · exact .inl hs
    · exact .inr hs
  rcases hcases hr hi with ⟨old, hs, hid, hn⟩ | ⟨P, rfl, hP⟩
  · rcases hcases hr' hi' with ⟨old', hs', hid', hn'⟩ | ⟨Q, rfl, hQ⟩
    · exact huniq hs hs' hid hid'
    · obtain ⟨Q₀, before, ho, howner, ht⟩ := hlinks.ownedBorrow_origin hQ hi'
      have he := huniq hs (hloan.append (.resLoan rfl rfl ho)) hid howner
      change π_l ++ (.loan :: Q₀) = π at he
      have hp : Path.IsPrefix π_l (π_l ++ (.loan :: Q₀)) := ⟨rfl, ⟨_, rfl⟩⟩
      rw [he] at hp
      exact (hn hp).elim
  · rcases hcases hr' hi' with ⟨old', hs', hid', hn'⟩ | ⟨Q, rfl, hQ⟩
    · obtain ⟨P₀, before, ho, howner, ht⟩ := hlinks.ownedBorrow_origin hP hi
      have he := huniq hs' (hloan.append (.resLoan rfl rfl ho)) hid' howner
      change π_l ++ (.loan :: P₀) = π' at he
      have hp : Path.IsPrefix π_l (π_l ++ (.loan :: P₀)) := ⟨rfl, ⟨_, rfl⟩⟩
      rw [he] at hp
      exact (hn' hp).elim
    · obtain ⟨P₀, before, ho, howner, ht⟩ := hlinks.ownedBorrow_origin hP hi
      obtain ⟨Q₀, before', ho', howner', ht'⟩ := hlinks.ownedBorrow_origin hQ hi'
      have he := huniq (hloan.append (.resLoan rfl rfl ho))
        (hloan.append (.resLoan rfl rfl ho')) howner howner'
      have hPQ : Q₀ = P₀ := (List.cons.inj (List.append_cancel_left (congrArg Path.projs he))).2
      subst Q₀
      have htrace : PathElems.borrowTrace Q = PathElems.borrowTrace P := ht'.symm.trans ht
      apply EnvRead.ownedBorrow_paths_eq_of_trace hr hr' hi hi' rfl
      cases res_b with
      | false =>
          change PathElems.borrowTrace (π_b.projs ++ (.deref :: Q)) =
            PathElems.borrowTrace (π_b.projs ++ (.deref :: P))
          rw [PathElems.borrowTrace_append, PathElems.borrowTrace_append]
          exact congrArg (fun trace => π_b.projs.borrowTrace ++ (none :: trace)) htrace
      | true =>
          change PathElems.borrowTrace (π_b.projs ++ (.loan :: .deref :: Q)) =
            PathElems.borrowTrace (π_b.projs ++ (.loan :: .deref :: P))
          rw [PathElems.borrowTrace_append, PathElems.borrowTrace_append]
          exact congrArg (fun trace => π_b.projs.borrowTrace ++ (none :: trace)) htrace

include hloan hborrow hdisj hlinks hwLoan hwBorrow in
theorem Env.activateReserved_borrowUnique (hwf : Env.WellFormed D Δ Γ Ω true) :
    ∀ {π π' k value value'}, EnvRead Ω₂ π value → EnvRead Ω₂ π' value' →
      value.mutBorrowId = some k → value'.mutBorrowId = some k → π' = π :=
  Env.activateReserved_borrowUnique_of_unique hloan hborrow hdisj hlinks hwLoan hwBorrow hwf.borrowUnique

include hwLoan in
private theorem Env.activateReserved_midLoan_cases
    {π : Path} {value : Value} {k : LoanId}
    (hr : EnvRead Ω₁ π value) (hid : value.loanId = some k) :
    (π = π_l ++ (if res then .loan :: reservedFuturePath vis β_l []
      else reservedFuturePath vis β_l []) ∧ k = ℓ) ∨
    ∃ before, EnvRead Ω π before ∧ before.loanId = some k ∧ ¬ Path.IsPrefix π_l π := by
  rcases hwLoan.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ |
    ⟨Q, hπ, hn, old, hs, hw⟩
  · exact .inr ⟨value, hs, hid, hd.1⟩
  · have hv : value ≠ .activatedResLoan α_l p_l current.toBC β_l
        (latestFuture f_l ts_l) (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) := by
      intro he
      subst value
      cases hid
    obtain ⟨R, hQ, hi⟩ := hs.activation_loan_payload hv (by intro he; subst value; cases hid)
    obtain ⟨rfl, he⟩ := hi.activation_leaf_value (by
      intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    subst value
    exact .inl ⟨by rw [hπ, hQ], (Option.some.inj hid).symm⟩
  · refine .inr ⟨old, hs, (hw.ownedLoanId_eq_of_nonempty hn).trans hid, ?_⟩
    intro hp
    have hlen := hp.2.length_le
    have he : π_l.projs.length = (π.projs ++ Q).length := congrArg (fun p : Path => p.projs.length) hπ
    simp only [List.length_append] at he
    have hQ : Q.length = 0 := by omega
    exact hn (List.length_eq_zero_iff.mp hQ)

include hdisj hwLoan hwBorrow in
private theorem Env.activateReserved_loan_cases
    {π : Path} {value : Value} {k : LoanId}
    (hr : EnvRead Ω₂ π value) (hid : value.loanId = some k) :
    (π = π_l ++ (if res then .loan :: reservedFuturePath vis β_l []
      else reservedFuturePath vis β_l []) ∧ k = ℓ) ∨
    (∃ before, EnvRead Ω π before ∧ before.loanId = some k ∧ ¬ Path.IsPrefix π_l π) ∨
    ∃ Q, π = π_b ++ (if res_b then .loan :: .deref :: Q else .deref :: Q) ∧ Read returned Q value := by
  rcases hwBorrow.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ |
    ⟨Q, hπ, hn, old, hs, hw⟩
  · rcases Env.activateReserved_midLoan_cases hwLoan hs hid with hown | hsource
    · exact .inl hown
    · exact .inr (.inl hsource)
  · have hv : value ≠ .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned) := by
      intro he
      subst value
      cases hid
    obtain ⟨R, hQ, hi⟩ := hs.activation_borrow_payload hv
    rcases hi.single_child (Value.single_child_of_equations (e := .deref) (inner := returned)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨hR, he⟩ | ⟨S, hR, hr⟩
    · subst value
      cases hid
    · exact .inr (.inr ⟨S, by rw [hπ, hQ, hR], hr⟩)
  · rcases Env.activateReserved_midLoan_cases hwLoan hs
      ((hw.ownedLoanId_eq_of_nonempty hn).trans hid) with ⟨he, hk⟩ | hsource
    · have hp : Path.IsPrefix π_l π := by
        rw [he]
        exact ⟨rfl, ⟨_, rfl⟩⟩
      have hp' : Path.IsPrefix π π_b := by
        rw [hπ]
        exact ⟨rfl, ⟨_, rfl⟩⟩
      exact (hdisj.1 ⟨hp.1.trans hp'.1, hp.2.trans hp'.2⟩).elim
    · exact .inr (.inl hsource)

include hloan hdisj hlinks hwLoan hwBorrow in
theorem Env.activateReserved_loanUnique_of_unique
    (huniq : ∀ {π π' k value value'}, EnvRead Ω π value → EnvRead Ω π' value' →
      value.loanId = some k → value'.loanId = some k → π' = π)
    (hshared : returned.SharedLoanUnique) :
    ∀ {π π' k value value'}, EnvRead Ω₂ π value → EnvRead Ω₂ π' value' →
      value.loanId = some k → value'.loanId = some k → π' = π := by
  have hsourceUnique : ∀ {P Q value value' k}, Read current P value → Read current Q value' →
      value.loanId = some k → value'.loanId = some k → Q = P := by
    intro P Q value value' k hp hq hi hi'
    have he := huniq (hloan.append (.resLoan rfl rfl hp))
      (hloan.append (.resLoan rfl rfl hq)) hi hi'
    exact (List.cons.inj (List.append_cancel_left (congrArg Path.projs he))).2
  have hsourceMem : ∀ {P value k}, Read current P value → value.loanId = some k → k ∈ Ω.loanSet := by
    intro P value k hp hi
    exact (hloan.append (.resLoan rfl rfl hp)).loanSet_subset (Value.loanId_mem_loanSet hi)
  have hownMem : ℓ ∈ Ω.loanSet :=
    hloan.loanSet_subset (Value.loanId_mem_loanSet
      (v := .resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l) rfl)
  have hnoOwn : ∀ {Q value}, Read returned Q value → value.loanId = some ℓ → False := by
    intro Q value hr hi
    rcases hlinks.ownedLoan_origin hr hi with ⟨Q₀, before, hs, hid⟩ | hfresh
    · have he := huniq hloan (hloan.append (.resLoan rfl rfl hs)) rfl hid
      have hlen : (π_l.projs ++ (.loan :: Q₀)).length = π_l.projs.length :=
        congrArg (fun p : Path => p.projs.length) he
      simp only [List.length_append, List.length_cons] at hlen
      omega
    · exact hfresh hownMem
  have hown : ∀ {π value}, EnvRead Ω₂ π value → value.loanId = some ℓ →
      π = π_l ++ (if res then .loan :: reservedFuturePath vis β_l []
        else reservedFuturePath vis β_l []) := by
    intro π value hr hi
    rcases Env.activateReserved_loan_cases hdisj hwLoan hwBorrow hr hi with
      ⟨he, hk⟩ | ⟨before, hs, hid, hn⟩ | ⟨Q, he, hr⟩
    · exact he
    · have he := huniq hloan hs rfl hid
      subst π
      exact (hn ⟨rfl, List.prefix_rfl⟩).elim
    · exact (hnoOwn hr hi).elim
  intro π π' k value value' hr hr' hi hi'
  by_cases hk : k = ℓ
  · subst k
    exact (hown hr' hi').trans (hown hr hi).symm
  have hcases : ∀ {π value}, EnvRead Ω₂ π value → value.loanId = some k →
      (∃ before, EnvRead Ω π before ∧ before.loanId = some k ∧ ¬ Path.IsPrefix π_l π) ∨
      ∃ Q, π = π_b ++ (if res_b then .loan :: .deref :: Q else .deref :: Q) ∧ Read returned Q value := by
    intro π value hr hi
    rcases Env.activateReserved_loan_cases hdisj hwLoan hwBorrow hr hi with ⟨he, hid⟩ | hs | hs
    · exact (hk hid).elim
    · exact .inl hs
    · exact .inr hs
  rcases hcases hr hi with ⟨old, hs, hid, hn⟩ | ⟨P, rfl, hP⟩
  · rcases hcases hr' hi' with ⟨old', hs', hid', hn'⟩ | ⟨Q, rfl, hQ⟩
    · exact huniq hs hs' hid hid'
    · rcases hlinks.ownedLoan_origin hQ hi' with ⟨Q₀, before, ho, howner⟩ | hfresh
      · have he := huniq hs (hloan.append (.resLoan rfl rfl ho)) hid howner
        change π_l ++ (.loan :: Q₀) = π at he
        have hp : Path.IsPrefix π_l (π_l ++ (.loan :: Q₀)) := ⟨rfl, ⟨_, rfl⟩⟩
        rw [he] at hp
        exact (hn hp).elim
      · exact (hfresh (hs.loanSet_subset (Value.loanId_mem_loanSet hid))).elim
  · rcases hcases hr' hi' with ⟨old', hs', hid', hn'⟩ | ⟨Q, rfl, hQ⟩
    · rcases hlinks.ownedLoan_origin hP hi with ⟨P₀, before, ho, howner⟩ | hfresh
      · have he := huniq hs' (hloan.append (.resLoan rfl rfl ho)) hid' howner
        change π_l ++ (.loan :: P₀) = π' at he
        have hp : Path.IsPrefix π_l (π_l ++ (.loan :: P₀)) := ⟨rfl, ⟨_, rfl⟩⟩
        rw [he] at hp
        exact (hn' hp).elim
      · exact (hfresh (hs'.loanSet_subset (Value.loanId_mem_loanSet hid'))).elim
    · have he := hlinks.ownedLoan_unique @hsourceUnique @hsourceMem hshared hP hQ hi hi'
      cases he
      rfl

include hloan hdisj hlinks hwLoan hwBorrow in
theorem Env.activateReserved_loanUnique (hwf : Env.WellFormed D Δ Γ Ω true)
    (hshared : returned.SharedLoanUnique) :
    ∀ {π π' k value value'}, EnvRead Ω₂ π value → EnvRead Ω₂ π' value' →
      value.loanId = some k → value'.loanId = some k → π' = π :=
  Env.activateReserved_loanUnique_of_unique hloan hdisj hlinks hwLoan hwBorrow
    hwf.loanUnique hshared

include hloan hlinks hwLoan hwBorrow in
/-- A pinned mutable borrow after the activation comes from one before it. -/
theorem Env.activateReserved_pinnedMutBorrow_origin
    {π : Path} {k : LoanId} {a₀ : Lifetime} {β_c : Option Lifetime} {promise₀ promise view : BC.Value} {value : Value}
    (hr : EnvRead Ω₂ π (.pinnedMutBorrow k a₀ β_c promise₀ promise view value)) :
    ∃ π₀ b₀ β'_c promise' view' value',
      EnvRead Ω π₀ (.pinnedMutBorrow k b₀ β'_c promise₀ promise' view' value') := by
  have hmid : ∀ {ρ : Path} {b₀ : Lifetime} {β'_c : Option Lifetime} {q q' : BC.Value} {w : Value},
      EnvRead Ω₁ ρ (.pinnedMutBorrow k b₀ β'_c promise₀ q q' w) →
      ∃ π₀ b₀ β''_c promise' view' value',
        EnvRead Ω π₀ (.pinnedMutBorrow k b₀ β''_c promise₀ promise' view' value') := by
    intro ρ b₀ β'_c q q' w hs
    rcases hwLoan.read_cases hs with ⟨hd, ho⟩ | ⟨R, hπ, ho⟩ | ⟨R, hπ, hn, old, ho, hw⟩
    · exact ⟨ρ, b₀, β'_c, q, q', w, ho⟩
    · obtain ⟨S, hR, hi⟩ := ho.activation_loan_payload
        (by intro he; cases he) (by intro he; cases he)
      have he := (hi.activation_leaf_value (by
        intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
      cases he
    · obtain ⟨w₀, rfl⟩ := hw.pinnedMutBorrow_ancestor hn
      exact ⟨ρ, b₀, β'_c, q, q', w₀, ho⟩
  rcases hwBorrow.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ | ⟨Q, hπ, hn, old, hs, hw⟩
  · exact hmid hs
  · obtain ⟨R, hQ, hi⟩ := hs.activation_borrow_payload (by intro he; cases he)
    rcases hi.single_child (Value.single_child_of_equations (e := .deref) (inner := returned)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨hR, he⟩ | ⟨S, hR, hi'⟩
    · cases he
    · obtain ⟨S₀, b₀, β'_c, promise', view', value', hsource, -⟩ :=
        hlinks.pinnedMutBorrowOrigins.read hi'
      exact ⟨π_l ++ (.loan :: S₀), b₀, β'_c, promise', view', value',
        hloan.append (.resLoan rfl rfl hsource)⟩
  · obtain ⟨w₀, rfl⟩ := hw.pinnedMutBorrow_ancestor hn
    exact hmid hs

include hloan hborrow hdisj hlinks hwLoan hwBorrow in
/-- The activation keeps the loan of every pinned mutable borrow. -/
theorem Env.activateReserved_pinnedLoans (hpin : Env.PinnedLoans Ω) : Env.PinnedLoans Ω₂ := by
  intro π k a₀ β_c promise₀ promise view value hr
  obtain ⟨π₀, b₀, _, promise', view', value', hs⟩ :=
    Env.activateReserved_pinnedMutBorrow_origin hloan hlinks hwLoan hwBorrow hr
  obtain ⟨π_m, visible, c₀, c, future, suffix, hml⟩ := hpin hs
  obtain ⟨π', visible', c', suffix', ht⟩ :=
    Env.activateReserved_mutLoan_target hloan hborrow hdisj hlinks hwLoan hwBorrow hml
  exact ⟨π', visible', c₀, c', future, suffix', ht⟩

include hloan hborrow hdisj hlinks hreturn hwLoan hwBorrow in
/-- The pinned analogue of `Env.activateReserved_cmb_target`, with the promised view. -/
theorem Env.activateReserved_pmb_target
    {π : Path} {k : LoanId} {a₀ : Lifetime} {β_c : Option Lifetime} {promise₀ promise stored : BC.Value} {value : Value}
    (hr : EnvRead Ω π (.pinnedMutBorrow k a₀ β_c promise₀ promise stored value))
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) :
    ∃ π' β'_c p' c' value',
      EnvRead Ω₂ π' (.pinnedMutBorrow k a₀ β'_c promise₀ p' c' value') ∧
        BC.Subtype D Δ.toBC Γ ∅ p' promise ∧
        BC.Subtype D Δ.toBC Γ ∅ value'.toBC value.toBC := by
  have hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC := Env.activateReserved_mid_annotationsWf hloan hwLoan hΩw
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current)
      hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    obtain ⟨R, β'_c, p', c', value', ht, -, hpp, hc⟩ := hlinks.pinnedMutBorrowTargets.readC hi
    exact ⟨π_b ++ (if res_b then .loan :: .deref :: R else .deref :: R), β'_c, p', c', value',
      Env.activateReserved_returned_read hwBorrow ht, hpp, hc⟩
  · obtain ⟨middle, hm, htype₀⟩ := hwLoan.pmb_target_outside (.refl activation_loan_toBC) hloan hr hp
      (Env.AnnotationsWf.of_weak hΩw)
    have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
    have hn : ¬ Path.IsPrefix π_b π := by
      intro hpre
      have he := (hb₁.leaf_prefix_eq hm hpre
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
      cases he
    obtain ⟨last, ht, htype⟩ := hwBorrow.pmb_target_outside (.refl (activation_borrow_toBC hreturn))
      hb₁ hm hn hΩ₁a
    exact ⟨π, β_c, promise, stored, last, ht, .refl rfl, .transRule htype htype₀⟩

include hloan hborrow hdisj hlinks hreturn hwLoan hwBorrow in
/-- Activating a reserved pair keeps `pinned_links`, given the unicity of borrows afterwards. -/
theorem Env.activateReserved_pinnedLinksAt (hwf : Env.WellFormed D Δ Γ Ω true)
    (huniq : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω₂ π v → EnvRead Ω₂ π' v' →
      v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ → π' = π)
    (hpin : Env.PinnedLinksAt D Δ Γ Ω) : Env.PinnedLinksAt D Δ Γ Ω₂ := by
  have hback : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Value}
      {v_c : Value},
      EnvRead Ω₂ π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
      ∃ (π₀ : Path) (β₀ : Lifetime) (β'_c : Option Lifetime) (σ_p σ_c : BC.Value) (w_c : Value),
        EnvRead Ω π₀ (.pinnedMutBorrow ℓ β₀ β'_c τ_p_0 σ_p σ_c w_c) :=
    fun hr => Env.activateReserved_pinnedMutBorrow_origin hloan hlinks hwLoan hwBorrow hr
  have hloanT : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Value}
      {v_c : Value} {π_m : Path} {vis : Bool} {α_m : Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value},
      EnvRead Ω₂ π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
      EnvRead Ω π_m (.mutLoan vis ℓ α₀ α_m τ_f τs) →
      ∃ (π'' : Path) (vis' : Bool) (α_l' : Lifetime) (τs' : List BC.Value),
        EnvRead Ω₂ π'' (.mutLoan vis' ℓ α₀ α_l' τ_f τs') :=
    fun _ hml => Env.activateReserved_mutLoan_target hloan hborrow hdisj hlinks hwLoan hwBorrow hml
  exact hpin.transport
    (Env.pinnedOrigin_of_target hback
      (fun hr => Env.activateReserved_pmb_target hloan hborrow hdisj hlinks hreturn hwLoan hwBorrow
        hr (fun q hq => (hwf.bindingsWf q hq).weak hwf.declsWf)) huniq)
    hloanT

end Disjoint

end BorrowCheck.LLBCA

end
