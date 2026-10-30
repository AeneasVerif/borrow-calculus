module

public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Subtyping.Basic
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Contexts
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedResolve

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Env.ReservedRecordsRelR.weak_rlRbCompat {R : Value → Value → Prop} {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ Γ₀ : BC.LftCtx} {Ω Ω' : Env} (h : Env.ReservedRecordsRelR R D Δ Γ Ω Ω')
    (hs : Ω.WeakWellFormed D Δ Γ₀)
    (hw : ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ)
    {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId}
    {α_l₀ α_b₀ α_b β_l₀ β_b₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l p_b f_l f_b_0 f_b : BC.Value}
    {ts_l ts_b : List BC.Value} {vc : Value}
    (hl : EnvRead Ω' π_l (.resLoan res ℓ α_l₀ α_l p_l vc vis β_l₀ β_l f_l ts_l))
    (hb : EnvRead Ω' π_b (.resBorrow res_b ℓ α_b₀ α_b p_b ts_b β_b₀ β_b f_b_0 f_b)) :
    BC.Compat D f_l f_b := by
  obtain ⟨ρ_l, res₀, vis₀, a₀, p₀, c₀, b₀, ts₀, hl₀, hp, hpos, htrace⟩ :=
    h.resLoan_origin hl
  obtain ⟨ρ_b, res_b₀, a₁, ts₁, b₁, g₁, f₁, hb₀, hf, hpos', htrace'⟩ :=
    h.resBorrow_origin hb
  have hfb := (hb.weak_value hw).2.2.1
  exact (hs.rlRbCompat hl₀ hb₀).trans (hf.toCompatRec hs.declsWf hfb.toL).symm

theorem Env.ReservedRecordsRelR.weak_crlCrbCompat {R : Value → Value → Prop} {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ Γ₀ : BC.LftCtx} {Ω Ω' : Env} (h : Env.ReservedRecordsRelR R D Δ Γ Ω Ω')
    (hs : Ω.WeakWellFormed D Δ Γ₀)
    (hw : ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ)
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {β_l₀ β_b₀ β_l : Lifetime} {β_b : Option Lifetime}
    {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {vc : Value}
    (hl : EnvRead Ω' π_l (.cyclicResLoan vis ℓ Α_c β_l₀ β_l f_l ts_l vc))
    (hb : EnvRead Ω' π_b (.cyclicResBorrow ℓ Α_c β_b₀ β_b f_b_0 f_b p ts_b)) :
    BC.Compat D f_l f_b := by
  obtain ⟨ρ_l, vis₀, b₀, ts₀, c₀, hl₀, -, hpos, htrace⟩ := h.cyclicResLoan_origin hl
  obtain ⟨ρ_b, b₁, ts₁, g₁, f₁, hb₀, hf, hpos', htrace'⟩ := h.cyclicResBorrow_origin hb
  have hfb := (hb.weak_value hw).2.1
  exact (hs.crlCrbCompat hl₀ hb₀).trans (hf.toCompatRec hs.declsWf hfb.toL).symm

theorem EnvSubtypeAux.lookup_source {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Λ : Finset LoanId} {es es' : List EnvElem} {i : Nat} {v : Value}
    (h : EnvSubtypeAux D Δ Γ Λ es es') (hl : (Env.mk es).lookup i = some v) :
    ∃ v' Λ', (Env.mk es').lookup i = some v' ∧ Λ ⊆ Λ' ∧
      Subtype D Δ Γ ∅ Λ' v v' := by
  induction es generalizing Λ es' i with
  | nil => simp [Env.lookup, Env.bindings] at hl
  | cons e es ih =>
      cases es' with
      | nil =>
          cases e with
          | binding b v => cases h
          | frame => cases h
      | cons e' es' =>
          cases e with
          | frame =>
              cases e' with
              | binding b v => cases h
              | frame => simpa [Env.lookup, Env.bindings] using ih h hl
          | binding b w =>
              cases e' with
              | frame => cases h
              | binding b' w' =>
                  obtain ⟨rfl, hv, ht⟩ := h
                  cases i with
                  | zero =>
                      simp [Env.lookup, Env.bindings] at hl
                      subst v
                      exact ⟨w', Λ, rfl, Finset.Subset.refl _, hv⟩
                  | succ i =>
                      have hl' : (Env.mk es).lookup i = some v := by
                        simpa [Env.lookup, Env.bindings] using hl
                      obtain ⟨u, Λ', hu, hΛ, hsub⟩ := ih ht hl'
                      exact ⟨u, Λ', by simpa [Env.lookup, Env.bindings] using hu,
                        Finset.Subset.trans Finset.subset_union_left hΛ, hsub⟩

theorem EnvSubtype.lookup_source {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Ω Ω' : Env} {i : Nat} {v : Value}
    (h : EnvSubtype D Δ Γ Ω Ω') (hl : Ω.lookup i = some v) :
    ∃ v' Λ, Ω'.lookup i = some v' ∧ Ω.loanSet ⊆ Λ ∧ Subtype D Δ Γ ∅ Λ v v' :=
  EnvSubtypeAux.lookup_source h hl

theorem EnvSubtype.cyclicLoan_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω')
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hr : EnvRead Ω' π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ π₀ vis₀ β τs₀,
      EnvRead Ω π₀ (.cyclicMutLoan vis₀ ℓ Α_c β τ_f τs₀) ∧
      π₀.pos = π.pos ∧ PathElems.branches π₀.projs = PathElems.branches π.projs := by
  cases hr with
  | base hl hr =>
      obtain ⟨v, Λ, hv, hΛ, hsub⟩ := h.lookup hl
      obtain ⟨Q, vis₀, β, ts, hread, hbranches⟩ := hsub.cyclicLinks.loanOrigin hr
      exact ⟨⟨π.pos, Q⟩, vis₀, β, ts, .base hv hread, rfl, hbranches⟩

theorem EnvSubtype.cyclicLoan_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω')
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hr : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ π' vis' β τs',
      EnvRead Ω' π' (.cyclicMutLoan vis' ℓ Α_c β τ_f τs') ∧
      π'.pos = π.pos ∧ PathElems.branches π'.projs = PathElems.branches π.projs := by
  cases hr with
  | base hl hr =>
      obtain ⟨v', Λ, hv', hΛ, hsub⟩ := h.lookup_source hl
      obtain ⟨Q, vis', β, ts, hread, hbranches⟩ := hsub.cyclicLinks.loanTarget hr
      exact ⟨⟨π.pos, Q⟩, vis', β, ts, .base hv' hread, rfl, hbranches⟩

theorem EnvSubtype.cyclicBorrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω')
    {π : Path} {ℓ : LoanId} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hr : EnvRead Ω' π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ π₀ β τ₀_p_0 τ₀_p τ₀_c_0 τ₀_c v₀_c,
      EnvRead Ω π₀ (.cyclicMutBorrow ℓ Α_c β τ₀_p_0 τ₀_p τ₀_c_0 τ₀_c v₀_c) ∧
      v₀_c.ContentRel D Δ v_c ∧
      π₀.pos = π.pos ∧ PathElems.borrowTrace π₀.projs = PathElems.borrowTrace π.projs := by
  cases hr with
  | base hl hr =>
      obtain ⟨v, Λ, hv, hΛ, hsub⟩ := h.lookup hl
      obtain ⟨Q, β, tp₀, tp, tc₀, tc, v₀_c, hread, hc, htrace⟩ := hsub.cyclicLinks.borrowOrigin hr
      exact ⟨⟨π.pos, Q⟩, β, tp₀, tp, tc₀, tc, v₀_c, .base hv hread, hc, rfl, htrace⟩

theorem EnvSubtype.cyclicBorrow_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω')
    {π : Path} {ℓ : LoanId} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ π' β τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c,
      EnvRead Ω' π' (.cyclicMutBorrow ℓ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c) ∧
      v_c.ContentRel D Δ v'_c ∧
      π'.pos = π.pos ∧ PathElems.borrowTrace π'.projs = PathElems.borrowTrace π.projs := by
  cases hr with
  | base hl hr =>
      obtain ⟨v', Λ, hv', hΛ, hsub⟩ := h.lookup_source hl
      obtain ⟨Q, β, tp₀, tp, tc₀, tc, v'_c, hread, hc, htrace⟩ := hsub.cyclicLinks.borrowTarget hr
      exact ⟨⟨π.pos, Q⟩, β, tp₀, tp, tc₀, tc, v'_c, .base hv' hread, hc, rfl, htrace⟩

theorem EnvSubtype.weak_cmlToCmb {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Γ₀ : BC.LftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω') (hw : Ω.WeakWellFormed D Δ Γ₀)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hr : EnvRead Ω' π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ π_b β τ_p_0 τ_p τ_c_0 τ_c v_c,
      EnvRead Ω' π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∧ CompatType D v_c τ_f := by
  obtain ⟨π₀, vis₀, β, ts, hl, -, -⟩ := h.cyclicLoan_origin hr
  obtain ⟨π_b, γ, tp₀, tp, tc₀, tc, v, hb, hc⟩ := hw.cmlToCmb hl
  obtain ⟨π_b', γ', tp'₀, tp', tc'₀, tc', v', hb', h₁, -, -⟩ := h.cyclicBorrow_target hb
  refine ⟨π_b', γ', tp'₀, tp', tc'₀, tc', v', hb', ?_⟩
  have hcontent := (hw.read hb).2.2.1
  exact BC.Compat.trans (BC.Compat.symm (h₁.weak_compat hw.declsWf hcontent).2) hc

theorem EnvSubtype.weak_cmbToCml {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Γ₀ : BC.LftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω') (hw : Ω.WeakWellFormed D Δ Γ₀)
    {π : Path} {ℓ : LoanId} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hr : EnvRead Ω' π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ π_l vis α τ_f τs,
      EnvRead Ω' π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) ∧ CompatType D v_c τ_f := by
  obtain ⟨π₀, γ, tp₀, tp, tc₀, tc, v₀, hb, h₀, -, -⟩ := h.cyclicBorrow_origin hr
  obtain ⟨π_l, vis, α, tf, ts, hl, hc⟩ := hw.cmbToCml hb
  obtain ⟨π_l', vis', α', ts', hl', -, -⟩ := h.cyclicLoan_target hl
  refine ⟨π_l', vis', α', tf, ts', hl', ?_⟩
  have hcontent := (hw.read hb).2.2.1
  exact BC.Compat.trans (BC.Compat.symm (h₀.weak_compat hw.declsWf hcontent).2) hc

private theorem EnvSubtype.reservedBorrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω') {π : Path} {v : Value}
    {d : ReservedDescriptor} (hr : EnvRead Ω' π v) (hd : v.reservedDescriptor = some d)
    (hside : d.Side false) :
    ∃ π₀ v₀, EnvRead Ω π₀ v₀ ∧ v₀.mutBorrowId = some d.loan ∧
      (match v₀ with | .mutBorrow .. => true | _ => false) = false ∧
      π₀.pos = π.pos ∧ π₀.projs.borrowTrace = π.projs.borrowTrace := by
  cases hr with
  | base hl hr =>
      obtain ⟨root, Λ, hroot, hΛ, hsub⟩ := h.lookup hl
      obtain ⟨Q, source, d₀, hs, hd₀, hrel, ht⟩ :=
        (Subtype.reservedRecordsR (R := fun _ _ => True) (fun _ => trivial) (fun _ => trivial)
          (fun _ _ => trivial) hsub).origin hr hd
      have hi := (Value.reservedDescriptor_sideId hd₀ (hrel.side hside)).trans
        (congrArg some hrel.loan)
      refine ⟨⟨π.pos, Q⟩, source, .base hroot hs, ?_, ?_, rfl, ht⟩
      · simpa only [Value.reservedSideId, Bool.false_eq_true, ↓reduceIte] using hi
      · cases source with
        | mutBorrow => cases hd₀
        | lit | var | tuple | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
        | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
        | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
        | box | adt | bot | ifThenElse | fnPtr | ghost => rfl

theorem EnvSubtype.borrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω')
    {π : Path} {ℓ : LoanId} {v : Value}
    (hr : EnvRead Ω' π v) (hid : v.mutBorrowId = some ℓ) :
    ∃ π₀ v₀, EnvRead Ω π₀ v₀ ∧ v₀.mutBorrowId = some ℓ ∧
      (match v₀ with | .mutBorrow .. => true | _ => false) =
        (match v with | .mutBorrow .. => true | _ => false) ∧ π₀.pos = π.pos ∧
      PathElems.borrowTrace π₀.projs = PathElems.borrowTrace π.projs := by
  rcases Value.mutBorrowId_eq_some_iff.mp hid with
    ⟨α₀, α, tp₀, tp, u, rfl⟩ | ⟨Α_c, α, tp₀, tp, tc₀, tc, u, rfl⟩ |
    ⟨_, α₀, α, p, ts, β₀, β, f₀, f, rfl⟩ | ⟨Α_c, β₀, β, f₀, f, p, ts, rfl⟩
  · cases hr with
    | base hl hr =>
        obtain ⟨root, Λ, hroot, hΛ, hsub⟩ := h.lookup hl
        obtain ⟨Q, β₀, β, tp', u', hr', htrace⟩ := hsub.mutBorrowOrigin hr
        exact ⟨⟨π.pos, Q⟩, .mutBorrow ℓ β₀ β tp₀ tp' u', .base hroot hr',
          rfl, rfl, rfl, htrace⟩
  · obtain ⟨π₀, β, tp'₀, tp', tc'₀, tc', u₀, hr', -, hpos, htrace⟩ := h.cyclicBorrow_origin hr
    exact ⟨π₀, .cyclicMutBorrow ℓ Α_c β tp'₀ tp' tc'₀ tc' u₀, hr', rfl, rfl, hpos, htrace⟩
  · exact h.reservedBorrow_origin hr rfl (by simp [ReservedDescriptor.Side])
  · exact h.reservedBorrow_origin hr rfl (by simp [ReservedDescriptor.Side])

theorem EnvSubtype.weak_borrowUnique {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Γ₀ : BC.LftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω') (hw : Ω.WeakWellFormed D Δ Γ₀)
    {π π' : Path} {ℓ : LoanId} {v v' : Value}
    (hr : EnvRead Ω' π v) (hr' : EnvRead Ω' π' v')
    (hid : v.mutBorrowId = some ℓ) (hid' : v'.mutBorrowId = some ℓ) : π' = π := by
  obtain ⟨π₀, v₀, h₀, hid₀, hkind, hpos, htrace⟩ := h.borrow_origin hr hid
  obtain ⟨π₀', v₀', h₀', hid₀', hkind', hpos', htrace'⟩ := h.borrow_origin hr' hid'
  have he := hw.borrowUnique h₀ h₀' hid₀ hid₀'
  subst π₀'
  have htargetPos : π.pos = π'.pos := hpos.symm.trans hpos'
  have htargetTrace : PathElems.borrowTrace π'.projs = PathElems.borrowTrace π.projs :=
    htrace'.symm.trans htrace
  exact EnvRead.ownedBorrow_paths_eq_of_trace hr hr' hid hid' htargetPos htargetTrace

end BorrowCheck.LLBCA

end
