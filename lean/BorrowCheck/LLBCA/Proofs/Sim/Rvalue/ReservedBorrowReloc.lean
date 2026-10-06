module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.NestedReadRelocation
public import BorrowCheck.LLBCA.Proofs.Retarget

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem EnvRead.consAnon_leaf_cases {Ω : Env} {head v : Value} {π : Path}
    (hchildren : ∀ e, head.childAt e = none) (hr : EnvRead (Env.consAnon head Ω) π v) :
    (π = ⟨0, []⟩ ∧ v = head) ∨
      ∃ ρ, π = ⟨ρ.pos + 1, ρ.projs⟩ ∧ EnvRead Ω ρ v := by
  rcases π with ⟨i, P⟩
  cases i with
  | zero =>
      have hread := consAnon_envRead_zero.mp hr
      cases P with
      | nil => exact Or.inl ⟨rfl, hread.det (.base rfl rfl)⟩
      | cons e P =>
          obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp hread
          rw [hchildren e] at hc
          cases hc
  | succ i =>
      exact Or.inr ⟨⟨i, P⟩, rfl, consAnon_envRead_succ.mp hr⟩

private theorem Value.loanId_mem_loanSet {v : Value} {ℓ : LoanId}
    (h : v.loanId = some ℓ) : ℓ ∈ v.loanSet := by
  rcases Value.loanId_eq_some_iff.mp h with
    ⟨vis, a₀, a, f, ts, rfl⟩ | ⟨vis, A, a, f, ts, rfl⟩ | ⟨vis, a, c, rfl⟩ |
    ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, rfl⟩ | ⟨vis, A, b₀, b, f, ts, c, rfl⟩
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]

private theorem Value.borrowId_mem_loanSet {v : Value} {ℓ : LoanId}
    (h : v.mutBorrowId = some ℓ) : ℓ ∈ v.loanSet := by
  rcases Value.mutBorrowId_eq_some_iff.mp h with
    ⟨a₀, a, p, c, rfl⟩ | ⟨A, a, p, c, v, rfl⟩ |
    ⟨_, a₀, a, p, ts, b₀, b, f, rfl⟩ | ⟨A, b₀, b, f, p, ts, rfl⟩
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]

private theorem Value.loanId_stable {v : Value} {ℓ : LoanId}
    (h : v.loanId = some ℓ) :
    v.mutableSpineHead = false ∨
      ∃ res a₀ a p c vis b₀ b f ts, v = .resLoan res ℓ a₀ a p c vis b₀ b f ts := by
  rcases Value.loanId_eq_some_iff.mp h with
    ⟨vis, a₀, a, f, ts, rfl⟩ | ⟨vis, A, a, f, ts, rfl⟩ | ⟨vis, a, c, rfl⟩ |
    ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, rfl⟩ | ⟨vis, A, b₀, b, f, ts, c, rfl⟩
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, rfl⟩
  · exact .inl rfl

/-- Fresh reservation creation retains the selected value under the new RL.
All old links are transported by actual nested reads; the held RB supplies
exactly the new fresh pair. -/
theorem wf_reservedBorrow_relocate {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {root current : Value} {i : Nat} {P : PathElems}
    {ℓ : LoanId} {α β : Lifetime} {τ_p τ_f : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hlook : Ω.lookup i = some root) (hcut : MutRead root P current)
    (hwrite : EnvWrite Ω ⟨i, P⟩
      (.resLoan true ℓ α (some α) τ_p current true β β τ_f []) Ω')
    (hloanWf : (Value.resLoan true ℓ α (some α) τ_p current true β β τ_f []).WellFormed D Δ Γ ∅)
    (hborrowWf : (Value.resBorrow true ℓ α α τ_p [] β (some β) τ_f).WellFormed D Δ Γ ∅)
    (hloanLive : (Value.resLoan true ℓ α (some α) τ_p current true β β τ_f []).AllValidLifetimes Γ)
    (hborrowLive : (Value.resBorrow true ℓ α α τ_p [] β (some β) τ_f).AllValidLifetimes Γ)
    (hfresh : ℓ ∉ Ω.loanSet) (hnoBot : PathElem.bot ∉ P) (hpath : root.UnfoldedPath P) :
    Env.WellFormedAndLive D Δ Γ
      (Env.consAnon (.resBorrow true ℓ α α τ_p [] β (some β) τ_f) Ω') := by
  let loan := Value.resLoan true ℓ α (some α) τ_p current true β β τ_f []
  let borrow := Value.resBorrow true ℓ α α τ_p [] β (some β) τ_f
  have hchild : loan.childAt .loan = some current := rfl
  have honly : ∀ e c, loan.childAt e = some c → e = .loan ∧ c = current := by
    intro e c he
    cases e with
    | loan =>
        simp only [loan, Value.childAt, Option.some.injEq] at he
        exact ⟨rfl, he.symm⟩
    | deref | var | bot | cycle | field | ifThenElse => simp [loan, Value.childAt] at he
  have hleaf : ∀ e, borrow.childAt e = none := by
    intro e
    cases e with
    | deref | var | bot | cycle | field | loan | ifThenElse => rfl
  have hnewread : EnvRead Ω' ⟨i, P⟩ loan := by
    cases hwrite with
    | base hl hw he =>
        subst Ω'
        exact .base (Env.lookup_update_self hl) hw.readback
  have stableForward : ∀ {π v}, EnvRead Ω π v → v.mutableSpineHead = false →
      ∃ ρ, EnvRead (Env.consAnon borrow Ω') ρ v := by
    intro π v hr hs
    obtain ⟨ρ, hρ, hr'⟩ := hwrite.nest_stable_read hlook hcut hchild hs hr
    exact ⟨⟨ρ.pos + 1, ρ.projs⟩, consAnon_envRead_succ.mpr hr'⟩
  have borrowForward : ∀ {π k a₀ a p c}, EnvRead Ω π (.mutBorrow k a₀ a p c) →
      ∃ ρ c', EnvRead (Env.consAnon borrow Ω') ρ (.mutBorrow k a₀ a p c') := by
    intro π k a₀ a p c hr
    obtain ⟨ρ, c', hρ, hr'⟩ := hwrite.nest_mutBorrow_read hlook hcut hchild hr
    exact ⟨⟨ρ.pos + 1, ρ.projs⟩, c', consAnon_envRead_succ.mpr hr'⟩
  have reservedForward : ∀ {π res vis k a₀ a p c b₀ b f ts},
      EnvRead Ω π (.resLoan res k a₀ a p c vis b₀ b f ts) →
      ∃ ρ c', EnvRead (Env.consAnon borrow Ω') ρ (.resLoan res k a₀ a p c' vis b₀ b f ts) := by
    intro π res vis k a₀ a p c b₀ b f ts hr
    obtain ⟨ρ, c', hρ, hr'⟩ := hwrite.nest_resLoan_read hlook hcut hchild hr
    exact ⟨⟨ρ.pos + 1, ρ.projs⟩, c', consAnon_envRead_succ.mpr hr'⟩
  have stableOrigin : ∀ {ρ v}, EnvRead (Env.consAnon borrow Ω') ρ v →
      v.mutableSpineHead = false → v ≠ borrow → v ≠ loan → ∃ π, EnvRead Ω π v := by
    intro ρ v hr hs hnb hnl
    rcases hr.consAnon_leaf_cases hleaf with ⟨hp, hv⟩ | ⟨q, hp, hq⟩
    · exact (hnb hv).elim
    · rcases hwrite.nest_stable_origin hlook hcut honly hs hq with ⟨π, hπ, hv⟩ | ⟨he, hv⟩
      · exact ⟨π, hv⟩
      · exact (hnl hv).elim
  have rawBorrowOrigin : ∀ {ρ v k}, EnvRead Ω' ρ v → v.mutBorrowId = some k →
      ∃ π v₀, Env.NestedPath i P π ρ ∧ EnvRead Ω π v₀ ∧ v₀.mutBorrowId = some k := by
    intro ρ v k hr hid
    rcases Value.mutBorrowId_eq_some_iff.mp hid with
      ⟨a₀, a, p, c, rfl⟩ | ⟨A, a, p, c, v, rfl⟩ |
      ⟨_, a₀, a, p, ts, b₀, b, f, rfl⟩ | ⟨A, b₀, b, f, p, ts, rfl⟩
    · obtain ⟨π, c', hπ, hv⟩ := hwrite.nest_mutBorrow_origin hlook hcut hchild honly hr
      exact ⟨π, _, hπ, hv, rfl⟩
    · rcases hwrite.nest_stable_origin hlook hcut honly rfl hr with ⟨π, hπ, hv⟩ | ⟨he, hv⟩
      · exact ⟨π, _, hπ, hv, rfl⟩
      · simp at hv
    · rcases hwrite.nest_stable_origin hlook hcut honly rfl hr with ⟨π, hπ, hv⟩ | ⟨he, hv⟩
      · exact ⟨π, _, hπ, hv, rfl⟩
      · simp at hv
    · rcases hwrite.nest_stable_origin hlook hcut honly rfl hr with ⟨π, hπ, hv⟩ | ⟨he, hv⟩
      · exact ⟨π, _, hπ, hv, rfl⟩
      · simp at hv
  have rawBorrowUnique : ∀ {π π' k v v'}, EnvRead Ω' π v → EnvRead Ω' π' v' →
      v.mutBorrowId = some k → v'.mutBorrowId = some k → π' = π := by
    intro π π' k v v' hr hr' hid hid'
    obtain ⟨q, w, hq, hw, hwid⟩ := rawBorrowOrigin hr hid
    obtain ⟨q', w', hq', hw', hwid'⟩ := rawBorrowOrigin hr' hid'
    have he := hwf.borrowUnique hw hw' hwid hwid'
    subst q'
    exact hq'.functional hq
  have rawBorrowFresh : ∀ {π v}, EnvRead Ω' π v → v.mutBorrowId = some ℓ → False := by
    intro π v hr hid
    obtain ⟨q, w, hq, hw, hwid⟩ := rawBorrowOrigin hr hid
    exact hfresh (hw.loanSet_subset (Value.borrowId_mem_loanSet hwid))
  have rawLoanOrigin : ∀ {π k v}, EnvRead Ω' π v → v.loanId = some k →
      (∃ q before, Env.NestedPath i P q π ∧ EnvRead Ω q before ∧ before.loanId = some k) ∨
      (π = ⟨i, P⟩ ∧ k = ℓ) := by
    intro π k v hr hid
    rcases Value.loanId_stable hid with hs | ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, rfl⟩
    · rcases hwrite.nest_stable_origin hlook hcut honly hs hr with
        ⟨q, hq, hw⟩ | ⟨hp, hv⟩
      · exact .inl ⟨q, v, hq, hw, hid⟩
      · subst v
        exact .inr ⟨hp, (Option.some.inj hid).symm⟩
    · rcases hwrite.nest_resLoan_origin hlook hcut honly hr with
        ⟨q, c₀, hq, hw⟩ | ⟨hp, hv⟩
      · exact .inl ⟨q, _, hq, hw, rfl⟩
      · exact .inr ⟨hp, Option.some.inj (congrArg Value.loanId hv)⟩
  have rawLoanUnique : ∀ {π π' k v v'}, EnvRead Ω' π v → EnvRead Ω' π' v' →
      v.loanId = some k → v'.loanId = some k → π' = π := by
    intro π π' k v v' hr hr' hid hid'
    rcases rawLoanOrigin hr hid with ⟨q, before, hq, hw, hi⟩ | ⟨hp, rfl⟩
    · rcases rawLoanOrigin hr' hid' with ⟨q', before', hq', hw', hi'⟩ | ⟨hp', rfl⟩
      · have he := hwf.loanUnique hw hw' hi hi'
        subst q'
        exact hq'.functional hq
      · exact (hfresh (hw.loanSet_subset (Value.loanId_mem_loanSet hi))).elim
    · rcases rawLoanOrigin hr' hid' with ⟨q', before', hq', hw', hi'⟩ | ⟨hp', he⟩
      · exact (hfresh (hw'.loanSet_subset (Value.loanId_mem_loanSet hi'))).elim
      · exact hp'.trans hp.symm
  let R : Path → Path → Prop := fun a b =>
    (∃ ρ, Env.NestedPath i P a ρ ∧ b = shiftPath ρ) ∧ Env.NotAboveCut i P a
  have rAppend : ∀ {a b : Path} (e : PathElem), R a b → R (a ++ [e]) (b ++ [e]) := by
    rintro a b e ⟨⟨ρ, hρ, rfl⟩, hna⟩
    obtain ⟨h1, h2⟩ := Env.NestedPath.append ⟨hρ, hna⟩ e
    exact ⟨⟨ρ ++ [e], h1, (shiftPath_append ρ e).symm⟩, h2⟩
  have rFunctional : ∀ {a b b' : Path}, R a b → R a b' → b = b' := by
    rintro a b b' ⟨⟨ρ, hρ, rfl⟩, -⟩ ⟨⟨ρ', hρ', rfl⟩, -⟩
    rw [hρ.functional hρ']
  have rInjective : ∀ {a a' b : Path}, R a b → R a' b → a = a' := by
    rintro a a' b ⟨⟨ρ, hρ, rfl⟩, -⟩ ⟨⟨ρ', hρ', he⟩, -⟩
    cases shiftPath_injective he
    exact Env.NestedPath.injective hρ hρ'
  have forwardR : ∀ {π v}, v.mutableSpineHead = false → EnvRead Ω π v →
      ∃ ρ, R π ρ ∧ EnvRead (Env.consAnon borrow Ω') ρ v := by
    intro π v hs hr
    obtain ⟨⟨j, Q⟩, hρ, hr'⟩ := hwrite.nest_stable_read hlook hcut hchild hs hr
    exact ⟨⟨j + 1, Q⟩, ⟨⟨⟨j, Q⟩, hρ, rfl⟩, Env.NotAboveCut.of_stable hlook hcut hs hr⟩,
      consAnon_envRead_succ.mpr hr'⟩
  have backR : ∀ {ρ v}, v.mutableSpineHead = false → v ≠ borrow → v ≠ loan →
      EnvRead (Env.consAnon borrow Ω') ρ v → ∃ π, R π ρ ∧ EnvRead Ω π v := by
    intro ρ v hs hnb hnl hr
    rcases hr.consAnon_leaf_cases hleaf with ⟨hp, hv⟩ | ⟨q, rfl, hq⟩
    · exact (hnb hv).elim
    · rcases hwrite.nest_stable_origin hlook hcut honly hs hq with ⟨π, hπ, hv⟩ | ⟨he, hv⟩
      · refine ⟨π, ⟨⟨q, hπ, ?_⟩, Env.NotAboveCut.of_stable hlook hcut hs hv⟩, hv⟩
        obtain ⟨j, Q⟩ := q
        rfl
      · exact (hnl hv).elim
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := ?_
    mlToMb := ?_
    mbToMl := ?_
    cmlToCmb := ?_
    cmbToCml := ?_
    rlToRb := ?_
    rbToRl := ?_
    crlToCrb := ?_
    crbToCrl := ?_
    cyclicSetJustified := ?_
    cyclicSetComplete := ?_
    loanUnique := ?_
    borrowUnique := ?_
    sbToSl := ?_
    symbolicAgreement := fun hr hr' => by
      obtain ⟨q, hq⟩ := stableOrigin hr rfl (by simp [borrow]) (by simp [loan])
      obtain ⟨q', hq'⟩ := stableOrigin hr' rfl (by simp [borrow]) (by simp [loan])
      exact hwf.symbolicAgreement hq hq'
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨q, hq⟩ := stableOrigin hr rfl (by simp [borrow]) (by simp [loan])
      obtain ⟨q', hq'⟩ := stableOrigin hr' rfl (by simp [borrow]) (by simp [loan])
      exact hwf.symbolicConditionalAgreement hq hq'
    conditionalAgreement := fun hr hr' => by
      obtain ⟨q, hq⟩ := stableOrigin hr rfl (by simp [borrow]) (by simp [loan])
      obtain ⟨q', hq'⟩ := stableOrigin hr' rfl (by simp [borrow]) (by simp [loan])
      exact hwf.conditionalAgreement hq hq'
    allLive := ?_ }
  · intro entry hmem
    simp only [Env.bindings_consAnon, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hborrowWf
    · cases hwrite with
      | @base old out hl hw he =>
          have hr := Option.some.inj (hl.symm.trans hlook)
          subst old
          subst Ω'
          obtain ⟨⟨b, old⟩, hget, hval⟩ := Option.map_eq_some_iff.mp hlook
          simp only at hval
          subst old
          have hroot := hwf.bindingsWf (b, root) (List.mem_of_getElem? hget)
          have hout := hroot.write_pres hw hcut hloanWf
            (by simp only [Value.toBC, BC.Value.shape]) hnoBot hpath
          exact update_forall (P := fun w => w.WellFormed D Δ Γ ∅)
            hget hwf.bindingsWf hout entry hmem
  · intro π vis k a₀ a f ts hr
    obtain ⟨q, hq⟩ := stableOrigin hr rfl (by simp [borrow]) (by simp [loan])
    obtain ⟨q_b, b₀, b, p, c, hb, hrel⟩ := hwf.mlToMb hq
    obtain ⟨ρ, c', hρ⟩ := borrowForward hb
    exact ⟨ρ, b₀, b, p, c', hρ, hrel⟩
  · intro π k a₀ a p c hr
    rcases hr.consAnon_leaf_cases hleaf with ⟨hp, hv⟩ | ⟨q, hp, hq⟩
    · simp [borrow] at hv
    · obtain ⟨q₀, c₀, hq₀, hb⟩ := hwrite.nest_mutBorrow_origin hlook hcut hchild honly hq
      obtain ⟨q_l, vis, b₀, b, f, ts, hl, hrel⟩ := hwf.mbToMl hb
      obtain ⟨ρ, hρ⟩ := stableForward hl rfl
      exact ⟨ρ, vis, b₀, b, f, ts, hρ, hrel⟩
  · intro π vis k A a f ts hr
    obtain ⟨q, hq⟩ := stableOrigin hr rfl (by simp [borrow]) (by simp [loan])
    obtain ⟨q_b, b, p, c, v, hb, ht⟩ := hwf.cmlToCmb hq
    obtain ⟨ρ, hρ⟩ := stableForward hb rfl
    exact ⟨ρ, b, p, c, v, hρ, ht⟩
  · intro π k A b p c v hr
    obtain ⟨q, hq⟩ := stableOrigin hr rfl (by simp [borrow]) (by simp [loan])
    obtain ⟨q_l, vis, a, f, ts, hl, ht⟩ := hwf.cmbToCml hq
    obtain ⟨ρ, hρ⟩ := stableForward hl rfl
    exact ⟨ρ, vis, a, f, ts, hρ, ht⟩
  · intro π res vis k a₀ b₀ b a p f ts c hr
    rcases hr.consAnon_leaf_cases hleaf with ⟨hp, hv⟩ | ⟨q, hp, hq⟩
    · simp [borrow] at hv
    · rcases hwrite.nest_resLoan_origin hlook hcut honly hq with
        ⟨q₀, c₀, hq₀, hl⟩ | ⟨he, hv⟩
      · obtain ⟨q_b, res_b, ab, bb, pb, fb, tsb, hb, hp, hf⟩ := hwf.rlToRb hl
        obtain ⟨ρ, hρ⟩ := stableForward hb rfl
        exact ⟨ρ, res_b, ab, bb, pb, fb, tsb, hρ, hp, hf⟩
      · simp only [Value.resLoan.injEq] at hv
        rcases hv with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨⟨0, []⟩, true, _, _, _, _, [],
          .base rfl (.base rfl rfl), .refl rfl, .refl rfl⟩
  · intro π res_b k a₀ a b₀ b p f ts hr
    rcases hr.consAnon_leaf_cases hleaf with ⟨hp, hv⟩ | ⟨q, hp, hq⟩
    · simp only [borrow, Value.resBorrow.injEq] at hv
      rcases hv with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨⟨i + 1, P⟩, true, true, _, _, _, _, [], current,
        consAnon_envRead_succ.mpr hnewread, .refl rfl, .refl rfl⟩
    · rcases hwrite.nest_stable_origin hlook hcut honly rfl hq with
        ⟨q₀, hq₀, hb⟩ | ⟨he, hv⟩
      · obtain ⟨q_l, res, vis, al, bl, pl, fl, tsl, c, hl, hp, hf⟩ := hwf.rbToRl hb
        obtain ⟨ρ, c', hρ⟩ := reservedForward hl
        exact ⟨ρ, res, vis, al, bl, pl, fl, tsl, c', hρ, hp, hf⟩
      · simp at hv
  · intro π vis k A b₀ b f ts c hr
    obtain ⟨q, hq⟩ := stableOrigin hr rfl (by simp [borrow]) (by simp [loan])
    obtain ⟨q_b, bb, fb, p, tsb, hb, ht, hf⟩ := hwf.crlToCrb hq
    obtain ⟨ρ, hρ⟩ := stableForward hb rfl
    exact ⟨ρ, bb, fb, p, tsb, hρ, ht, hf⟩
  · intro π k A b₀ b f p ts hr
    obtain ⟨q, hq⟩ := stableOrigin hr rfl (by simp [borrow]) (by simp [loan])
    obtain ⟨q_l, vis, bl, fl, tsl, c, hl, ht, hf⟩ := hwf.crbToCrl hq
    obtain ⟨ρ, hρ⟩ := stableForward hl rfl
    exact ⟨ρ, vis, bl, fl, tsl, c, hρ, ht, hf⟩
  · constructor
    · intro ρ vis k Α_c α τ_f τs g hr hg hlive
      obtain ⟨π_l, hrel, hr₀⟩ := backR rfl (by simp [borrow]) (by simp [loan]) hr
      obtain ⟨π', ℓ', g', v', Q, w, hl', hle, hlive', hp⟩ :=
        hwf.cyclicSetJustified.1 hr₀ hg hlive
      obtain ⟨ρ', hrel', hl''⟩ := forwardR rfl hl'
      obtain ⟨q, hq, hp'⟩ := hp.mapEnvRel (fun a b => R b a) (fun e h => rAppend e h)
        (fun hr => forwardR rfl hr) (fun hr => forwardR rfl hr) (fun hr => forwardR rfl hr)
        (rAppend .loan hrel')
      cases rFunctional hq hrel
      exact ⟨ρ', ℓ', g', v', Q, w, hl'', hle, hlive', hp'⟩
    · intro ρ k Α_c β₀ β τ_f τ_p τs g hr hg hlive
      obtain ⟨π_b, hrel, hr₀⟩ := backR rfl (by simp [borrow]) (by simp [loan]) hr
      obtain ⟨π', ℓ', g', v', Q, w, hl', hle, hlive', hp⟩ :=
        hwf.cyclicSetJustified.2 hr₀ hg hlive
      obtain ⟨ρ', hrel', hl''⟩ := forwardR rfl hl'
      obtain ⟨q, hq, hp'⟩ := hp.mapEnvRel (fun a b => R b a) (fun e h => rAppend e h)
        (fun hr => forwardR rfl hr) (fun hr => forwardR rfl hr) (fun hr => forwardR rfl hr)
        (rAppend .loan hrel')
      cases rFunctional hq hrel
      exact ⟨ρ', ℓ', g', v', Q, w, hl'', hle, hlive', hp'⟩
  · exact hwf.cyclicSetComplete'.mapEnvRel R rInjective (fun e h => rAppend e h)
      (fun hr => backR rfl (by simp [borrow]) (by simp [loan]) hr)
      (fun hr => backR rfl (by simp [borrow]) (by simp [loan]) hr)
      (fun hr => backR rfl (by simp [borrow]) (by simp [loan]) hr)
      (fun hr => backR rfl (by simp [borrow]) (by simp [loan]) hr)
      (fun hr => backR rfl (by simp [borrow]) (by simp [loan]) hr)
  · intro π π' k v v' hr hr' hid hid'
    rcases hr.consAnon_leaf_cases hleaf with ⟨hp, hv⟩ | ⟨q, hp, hq⟩
    · subst v
      simp [borrow, Value.loanId] at hid
    · rcases hr'.consAnon_leaf_cases hleaf with ⟨hp', hv'⟩ | ⟨q', hp', hq'⟩
      · subst v'
        simp [borrow, Value.loanId] at hid'
      · have he := rawLoanUnique hq hq' hid hid'
        subst q'
        exact hp'.trans hp.symm
  · intro π π' k v v' hr hr' hid hid'
    rcases hr.consAnon_leaf_cases hleaf with ⟨hp, hv⟩ | ⟨q, hp, hq⟩
    · subst v
      have he : ℓ = k := Option.some.inj hid
      subst k
      rcases hr'.consAnon_leaf_cases hleaf with ⟨hp', hv'⟩ | ⟨q', hp', hq'⟩
      · exact hp'.trans hp.symm
      · exact (rawBorrowFresh hq' hid').elim
    · rcases hr'.consAnon_leaf_cases hleaf with ⟨hp', hv'⟩ | ⟨q', hp', hq'⟩
      · subst v'
        have he : ℓ = k := Option.some.inj hid'
        subst k
        exact (rawBorrowFresh hq hid).elim
      · have he := rawBorrowUnique hq hq' hid hid'
        subst q'
        exact hp'.trans hp.symm
  · intro π k a₀ t₀ a t hr
    obtain ⟨q, hq⟩ := stableOrigin hr rfl (by simp [borrow]) (by simp [loan])
    obtain ⟨q_l, vis, b, v_l, hl, hle, hs⟩ := hwf.sbToSl hq
    obtain ⟨ρ_l, hρ_l⟩ := stableForward hl rfl
    exact ⟨ρ_l, vis, b, v_l, hρ_l, hle, hs⟩
  · intro entry hmem
    simp only [Env.bindings_consAnon, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact hborrowLive
    · cases hwrite with
      | @base old out hl hw he =>
          have hr := Option.some.inj (hl.symm.trans hlook)
          subst old
          subst Ω'
          obtain ⟨⟨b, old⟩, hget, hval⟩ := Option.map_eq_some_iff.mp hlook
          simp only at hval
          subst old
          have hroot := hwf.allLive (b, root) (List.mem_of_getElem? hget)
          have hout := hroot.write hw hloanLive
          exact update_forall hget hwf.allLive hout entry hmem

end BorrowCheck.LLBCA

end
