module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PairingTransport
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedEndTransport
public import BorrowCheck.LLBCA.Proofs.RetargetLinks

@[expose] public section

namespace BorrowCheck.LLBCA

def Value.HasTypeTransport (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (source target : Value) : Prop :=
  ∀ {τ : BC.Value}, HasType D Δ Γ ∅ source τ → HasType D Δ Γ ∅ target τ

theorem Value.HasTypeTransport.refl {D Δ Γ} (v : Value) :
    Value.HasTypeTransport D Δ Γ v v := fun h => h

/-- Lean-only: the transport of the reserved pairing payload (`Env.WellFormed.crlToCrb`, D-CRL)
    along a change of a cyclic reserved loan's retained value. -/
def Value.CompatTransport (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (source target : Value) : Prop :=
  ∀ {τ_p : BC.Value}, (∃ τ_c, HasType D Δ Γ ∅ source τ_c ∧ BC.Compat D τ_c τ_p) →
    ∃ τ_c, HasType D Δ Γ ∅ target τ_c ∧ BC.Compat D τ_c τ_p

theorem Value.CompatTransport.refl {D Δ Γ} (v : Value) :
    Value.CompatTransport D Δ Γ v v := fun h => h

/-- A typing transport transports the reserved pairing payload (same witness type). -/
theorem Value.HasTypeTransport.compatTransport {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} (h : Value.HasTypeTransport D Δ Γ v w) : Value.CompatTransport D Δ Γ v w :=
  fun ⟨τ_c, ht, hc⟩ => ⟨τ_c, h ht, hc⟩

/-- Content subtyping steps transport the reserved pairing payload of a weakly well-formed
    retained value: compatibility ignores lifetimes (`Value.ContentRel.weak_compat`). -/
theorem Value.ContentRel.compatTransport {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} (h : Value.ContentRel D Δ v w) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) : Value.CompatTransport D Δ Γ v w :=
  fun hp => CompatType.reservedPayload
    (BC.Compat.trans (h.weak_compat hD hw).2.symm (HasType.reservedCompat hD hw hp))

/-- A value whose image is BC-below that of a weakly well-formed value transports the reserved
    pairing payload: compatibility ignores lifetimes, and the image of the new value types it
    (`HasType.refl`). -/
theorem Value.CompatTransport.of_subtypeBack {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Γ' : BC.LftCtx} {Α : BC.LftSet} {v w : Value} (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) (hsub : BC.Subtype D Δ.toBC Γ' Α w.toBC v.toBC) :
    Value.CompatTransport D Δ Γ v w :=
  fun hp => CompatType.reservedPayload
    ((hsub.toCompatRec_target hD (hw.toBC hD) hw.toBC_closed).trans
      (HasType.reservedCompat hD hw hp))

/-- The current types of two well-formed cyclic mutable borrows are compatible when the image of
    the second retained value is BC-below that of the first: compatibility ignores lifetimes. -/
theorem Value.cyclicMutBorrow_compat_of_subtypeBack {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Γ'' : BC.LftCtx} {Α Α' Α'' : BC.LftSet} {allowDead allowDead' : Bool}
    {ℓ ℓ' : LoanId} {Α_c Α'_c : BC.LftSet} {β β' : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value} {v v' : Value}
    (hD : D.WellFormed)
    (hwb : (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v).WellFormed D Δ Γ Α allowDead)
    (hwb' : (Value.cyclicMutBorrow ℓ' Α'_c β' τ'_p_0 τ'_p τ'_c_0 τ'_c v').WellFormed
      D Δ Γ' Α' allowDead')
    (hsub : BC.Subtype D Δ.toBC Γ'' Α'' v'.toBC v.toBC) : BC.Compat D τ_c τ'_c := by
  have hw := hwb.2.2.2.1.weak hD
  have hw' := hwb'.2.2.2.1.weak hD
  exact (hwb.2.2.1.wf_compat hD hw.toBCWF).symm.trans
    ((hsub.toCompatRec_target hD (hw.toBC hD) hw.toBC_closed).symm.trans
      (hwb'.2.2.1.wf_compat hD hw'.toBCWF))

/-- The retained value recorded by the reserved descriptor of a weakly well-formed value is
    weakly well formed. -/
theorem Value.WeakWellFormed.reservedCurrent {D : BC.DeclCtx} {Δ : TyVarCtx} {w v : Value}
    {d : ReservedDescriptor} (hw : w.WeakWellFormed D Δ) (hd : w.reservedDescriptor = some d)
    (hc : d.fixedCurrent = some v) : v.WeakWellFormed D Δ := by
  cases w with
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      simp only [Value.reservedDescriptor, Option.some.injEq] at hd
      subst hd
      simp only [Option.some.injEq] at hc
      subst hc
      exact hw.1
  | resLoan | resBorrow | cyclicResBorrow =>
      simp only [Value.reservedDescriptor, Option.some.injEq] at hd
      subst hd
      cases hc
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResLoan
  | ghost | activatedResBorrow | box | adt | bot | ifThenElse | fnPtr =>
      simp [Value.reservedDescriptor] at hd

/-- Reserved records related by content subtyping steps transport the reserved pairing payload
    when the source record's retained value is weakly well formed. -/
theorem ReservedDescriptor.RelR.of_steps_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : ReservedDescriptor} (hD : D.WellFormed)
    (hw : ∀ {v}, a.fixedCurrent = some v → v.WeakWellFormed D Δ)
    (h : ReservedDescriptor.RelX D Δ Γ a b) :
    ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ a b := by
  have hk := h.1
  have hc := h.2.2
  cases a with
  | mk af al ar ab ac acs ap =>
      cases b with
      | mk bf bl br bb bc bcs bp =>
          simp only [ReservedDescriptor.key, Prod.mk.injEq] at hk
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hk
          refine ⟨rfl, h.2.1, ?_, rfl⟩
          cases hc with
          | none => exact .none
          | some hs => exact .some (Value.ContentRel.compatTransport hs.toContentRel hD (hw rfl))

/-- A value read in an environment whose bindings are weakly well formed is weakly well
    formed. -/
theorem EnvRead.weakWellFormed_of_bindings {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    {π : Path} {v : Value} (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ)
    (hr : EnvRead Ω π v) : v.WeakWellFormed D Δ := by
  cases hr with
  | base hl hread =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hl
      exact (hΩw (b, _) hmem).read hread

theorem ReservedDescriptor.RelR.trans_types {D Δ Γ a b c}
    (h : ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ a b)
    (h' : ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ b c) :
    ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ a c := by
  refine ⟨h.1.trans h'.1, .transRule h'.2.1 h.2.1, ?_, h.2.2.2.trans h'.2.2.2⟩
  have hr := h.2.2.1
  have hr' := h'.2.2.1
  generalize a.fixedCurrent = av at hr ⊢
  generalize b.fixedCurrent = bv at hr hr'
  generalize c.fixedCurrent = cv at hr' ⊢
  cases hr with
  | none => cases hr'; exact .none
  | some hr =>
      cases hr' with
      | some hr' => exact .some (fun ht => hr' (hr ht))

/-- Proof-only endpoint transport allowing relocation between bindings.
    Occurrence/path uniqueness is a separate obligation, not assumed here. -/
structure Env.ReservedEndpointTransport (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (source target : Env) : Prop where
  origin : ∀ {π v d}, EnvRead target π v → v.reservedDescriptor = some d →
    ∃ π₀ v₀ d₀, EnvRead source π₀ v₀ ∧ v₀.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d₀ d
  target : ∀ {π v d}, EnvRead source π v → v.reservedDescriptor = some d →
    ∃ π₁ v₁ d₁, EnvRead target π₁ v₁ ∧ v₁.reservedDescriptor = some d₁ ∧
      ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d d₁

private theorem Option.rel_none_right {R : α → β → Prop} {x : Option α}
    (h : Option.Rel R x none) : x = none := by
  cases h
  rfl

private theorem Option.rel_none_left {R : α → β → Prop} {y : Option β}
    (h : Option.Rel R none y) : y = none := by
  cases h
  rfl

private theorem Option.rel_some_right {R : α → β → Prop} {x : Option α} {y : β}
    (h : Option.Rel R x (some y)) : ∃ a, x = some a ∧ R a y := by
  cases h with
  | some hr => exact ⟨_, rfl, hr⟩

private theorem Option.rel_some_left {R : α → β → Prop} {x : α} {y : Option β}
    (h : Option.Rel R (some x) y) : ∃ b, y = some b ∧ R x b := by
  cases h with
  | some hr => exact ⟨_, rfl, hr⟩

theorem Env.ReservedEndpointTransport.reservedPairs {D Δ} {Γ : LftCtx} {source target}
    (h : Env.ReservedEndpointTransport D Δ Γ source target)
    (hpairs : source.ReservedPairs D Δ Γ)
    (hcontent : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime}
      {f_l : BC.Value} {ts_l : List BC.Value} {v_c : Value},
      EnvRead target π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l v_c) →
      ∃ π_b β_b f_b₀ f_b p ts_b,
        EnvRead target π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b) ∧
          HasType D Δ Γ ∅ v_c p)
    :
    target.ReservedPairs D Δ Γ := by
  refine ⟨?_, ?_, ?_, ?_, hcontent⟩
  · intro π res vis ℓ a₀ b₀ β α p f ts current hr
    obtain ⟨π₀, v₀, d₀, hr₀, hd₀, hrel⟩ := h.origin hr rfl
    have hk : d₀.stableKey = (0, ℓ, [a₀, b₀], f) := hrel.1
    have hn := Option.rel_none_right hrel.2.2.1
    rw [d₀.eq_of_stableKey hk, hn] at hd₀
    obtain ⟨res₀, a, c₀, vis₀, b, ts₀, rfl⟩ := Value.reservedDescriptor_resLoan hd₀
    obtain ⟨π_b, res_b, a_b, b_b, p_b, f_b₀, f_b, ts_b, hb, hpb, hfb⟩ := hpairs.rlToRb hr₀
    obtain ⟨π_b', v_b, d_b, hb', hd_b, hrel_b⟩ := h.target hb rfl
    have hk_b : d_b.stableKey = (1, ℓ, [a₀, b₀], p_b) := hrel_b.1.symm
    have hn_b := Option.rel_none_left hrel_b.2.2.1
    rw [d_b.eq_of_stableKey hk_b, hn_b] at hd_b
    obtain ⟨res_b', a_b', ts_b', b_b', f_b₀', rfl⟩ := Value.reservedDescriptor_resBorrow hd_b
    exact ⟨π_b', res_b', a_b', b_b', p_b, f_b₀', d_b.contract, ts_b', hb',
      .transRule hrel.2.1 hpb, .transRule hrel_b.2.1 hfb⟩
  · intro π res_b ℓ a₀ a b₀ β p f₀ f ts hr
    obtain ⟨π₀, v₀, d₀, hr₀, hd₀, hrel⟩ := h.origin hr rfl
    have hk : d₀.stableKey = (1, ℓ, [a₀, b₀], p) := hrel.1
    have hn := Option.rel_none_right hrel.2.2.1
    rw [d₀.eq_of_stableKey hk, hn] at hd₀
    obtain ⟨res₀, a₀', ts₀, b₀', f₀', rfl⟩ := Value.reservedDescriptor_resBorrow hd₀
    obtain ⟨π_l, res, vis, a_l, b_l, p_l, f_l, ts_l, current, hl, hpl, hfl⟩ := hpairs.rbToRl hr₀
    obtain ⟨π_l', v_l, d_l, hl', hd_l, hrel_l⟩ := h.target hl rfl
    have hk_l : d_l.stableKey = (0, ℓ, [a₀, b₀], f_l) := hrel_l.1.symm
    have hn_l := Option.rel_none_left hrel_l.2.2.1
    rw [d_l.eq_of_stableKey hk_l, hn_l] at hd_l
    obtain ⟨res', a_l', c', vis', b_l', ts_l', rfl⟩ := Value.reservedDescriptor_resLoan hd_l
    exact ⟨π_l', res', vis', a_l', b_l', d_l.contract, f_l, ts_l', c', hl',
      .transRule hrel_l.2.1 hpl, .transRule hrel.2.1 hfl⟩
  · intro π vis ℓ Α_c b₀ β f ts current hr
    obtain ⟨π₀, v₀, d₀, hr₀, hd₀, hrel⟩ := h.origin hr rfl
    have hk : d₀.stableKey = (2, ℓ, [b₀], f) := hrel.1
    have hcs : d₀.cycleSet = Α_c := hrel.2.2.2
    obtain ⟨c₀, hc₀, htype⟩ := Option.rel_some_right hrel.2.2.1
    rw [d₀.eq_of_stableKey hk, hc₀, hcs] at hd₀
    obtain ⟨vis₀, β₀, ts₀, rfl, hcontract⟩ := Value.reservedDescriptor_cyclicResLoan hd₀
    obtain ⟨π_b, b_b, f_b₀, f_b, p, ts_b, hb, ht, hf⟩ := hpairs.crlToCrb hr₀
    obtain ⟨π_b', v_b, d_b, hb', hd_b, hrel_b⟩ := h.target hb rfl
    have hk_b : d_b.stableKey = (3, ℓ, [b₀], p) := hrel_b.1.symm
    have hcs_b : d_b.cycleSet = Α_c := hrel_b.2.2.2.symm
    have hn_b := Option.rel_none_left hrel_b.2.2.1
    rw [d_b.eq_of_stableKey hk_b, hn_b, hcs_b] at hd_b
    obtain ⟨b_b', ts_b', f_b₀', rfl⟩ := Value.reservedDescriptor_cyclicResBorrow hd_b
    exact ⟨π_b', b_b', f_b₀', d_b.contract, p, ts_b', hb', htype ht, .transRule hrel_b.2.1 hf⟩
  · intro π ℓ Α_c b₀ β f₀ f p ts hr
    obtain ⟨π₀, v₀, d₀, hr₀, hd₀, hrel⟩ := h.origin hr rfl
    have hk : d₀.stableKey = (3, ℓ, [b₀], p) := hrel.1
    have hcs : d₀.cycleSet = Α_c := hrel.2.2.2
    have hn := Option.rel_none_right hrel.2.2.1
    rw [d₀.eq_of_stableKey hk, hn, hcs] at hd₀
    obtain ⟨β₀, ts₀, f₀', rfl⟩ := Value.reservedDescriptor_cyclicResBorrow hd₀
    obtain ⟨π_l, vis, b_l, f_l, ts_l, current, hl, ht, hf⟩ := hpairs.crbToCrl hr₀
    obtain ⟨π_l', v_l, d_l, hl', hd_l, hrel_l⟩ := h.target hl rfl
    have hk_l : d_l.stableKey = (2, ℓ, [b₀], f_l) := hrel_l.1.symm
    have hcs_l : d_l.cycleSet = Α_c := hrel_l.2.2.2.symm
    obtain ⟨c', hc', htype⟩ := Option.rel_some_left hrel_l.2.2.1
    rw [d_l.eq_of_stableKey hk_l, hc', hcs_l] at hd_l
    obtain ⟨vis', b_l', ts_l', rfl, hcontract⟩ := Value.reservedDescriptor_cyclicResLoan hd_l
    exact ⟨π_l', vis', b_l', f_l, ts_l', c', hl', htype ht, .transRule hrel.2.1 hf⟩

/-- Transport the remaining reserved pairs after one identifier is consumed.
    Target absence and both endpoint maps are separate, actual obligations. -/
theorem Env.ReservedPairs.transport_except {D Δ} {Γ : LftCtx} {source target} {consumed : LoanId}
    (hpairs : source.ReservedPairs D Δ Γ)
    (hback : ∀ {π v d}, EnvRead target π v → v.reservedDescriptor = some d →
      ∃ π₀ v₀ d₀, EnvRead source π₀ v₀ ∧ v₀.reservedDescriptor = some d₀ ∧
        ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d₀ d)
    (hforward : ∀ {π v d}, EnvRead source π v → v.reservedDescriptor = some d →
      d.loan ≠ consumed →
      ∃ π₁ v₁ d₁, EnvRead target π₁ v₁ ∧ v₁.reservedDescriptor = some d₁ ∧
        ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d d₁)
    (habsent : ∀ {π v d}, EnvRead target π v → v.reservedDescriptor = some d → d.loan ≠ consumed)
    (hcontent : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime}
      {f_l : BC.Value} {ts_l : List BC.Value} {v_c : Value},
      EnvRead target π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l v_c) →
      ∃ π_b β_b f_b₀ f_b p ts_b,
        EnvRead target π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b) ∧
          HasType D Δ Γ ∅ v_c p)
    :
    target.ReservedPairs D Δ Γ := by
  refine ⟨?_, ?_, ?_, ?_, hcontent⟩
  · intro π res vis ℓ a₀ b₀ β α p f ts current hr
    have hne := habsent hr rfl
    obtain ⟨π₀, v₀, d₀, hr₀, hd₀, hrel⟩ := hback hr rfl
    have hk : d₀.stableKey = (0, ℓ, [a₀, b₀], f) := hrel.1
    have hn := Option.rel_none_right hrel.2.2.1
    rw [d₀.eq_of_stableKey hk, hn] at hd₀
    obtain ⟨res₀, a, c₀, vis₀, b, ts₀, rfl⟩ := Value.reservedDescriptor_resLoan hd₀
    obtain ⟨π_b, res_b, a_b, b_b, p_b, f_b₀, f_b, ts_b, hb, hpb, hfb⟩ := hpairs.rlToRb hr₀
    obtain ⟨π_b', v_b, d_b, hb', hd_b, hrel_b⟩ := hforward hb rfl hne
    have hk_b : d_b.stableKey = (1, ℓ, [a₀, b₀], p_b) := hrel_b.1.symm
    have hn_b := Option.rel_none_left hrel_b.2.2.1
    rw [d_b.eq_of_stableKey hk_b, hn_b] at hd_b
    obtain ⟨res_b', a_b', ts_b', b_b', f_b₀', rfl⟩ := Value.reservedDescriptor_resBorrow hd_b
    exact ⟨π_b', res_b', a_b', b_b', p_b, f_b₀', d_b.contract, ts_b', hb',
      .transRule hrel.2.1 hpb, .transRule hrel_b.2.1 hfb⟩
  · intro π res_b ℓ a₀ a b₀ β p f₀ f ts hr
    have hne := habsent hr rfl
    obtain ⟨π₀, v₀, d₀, hr₀, hd₀, hrel⟩ := hback hr rfl
    have hk : d₀.stableKey = (1, ℓ, [a₀, b₀], p) := hrel.1
    have hn := Option.rel_none_right hrel.2.2.1
    rw [d₀.eq_of_stableKey hk, hn] at hd₀
    obtain ⟨res₀, a₀', ts₀, b₀', f₀', rfl⟩ := Value.reservedDescriptor_resBorrow hd₀
    obtain ⟨π_l, res, vis, a_l, b_l, p_l, f_l, ts_l, current, hl, hpl, hfl⟩ := hpairs.rbToRl hr₀
    obtain ⟨π_l', v_l, d_l, hl', hd_l, hrel_l⟩ := hforward hl rfl hne
    have hk_l : d_l.stableKey = (0, ℓ, [a₀, b₀], f_l) := hrel_l.1.symm
    have hn_l := Option.rel_none_left hrel_l.2.2.1
    rw [d_l.eq_of_stableKey hk_l, hn_l] at hd_l
    obtain ⟨res', a_l', c', vis', b_l', ts_l', rfl⟩ := Value.reservedDescriptor_resLoan hd_l
    exact ⟨π_l', res', vis', a_l', b_l', d_l.contract, f_l, ts_l', c', hl',
      .transRule hrel_l.2.1 hpl, .transRule hrel.2.1 hfl⟩
  · intro π vis ℓ Α_c b₀ β f ts current hr
    have hne := habsent hr rfl
    obtain ⟨π₀, v₀, d₀, hr₀, hd₀, hrel⟩ := hback hr rfl
    have hk : d₀.stableKey = (2, ℓ, [b₀], f) := hrel.1
    have hcs : d₀.cycleSet = Α_c := hrel.2.2.2
    obtain ⟨c₀, hc₀, htype⟩ := Option.rel_some_right hrel.2.2.1
    rw [d₀.eq_of_stableKey hk, hc₀, hcs] at hd₀
    obtain ⟨vis₀, β₀, ts₀, rfl, hcontract⟩ := Value.reservedDescriptor_cyclicResLoan hd₀
    obtain ⟨π_b, b_b, f_b₀, f_b, p, ts_b, hb, ht, hf⟩ := hpairs.crlToCrb hr₀
    obtain ⟨π_b', v_b, d_b, hb', hd_b, hrel_b⟩ := hforward hb rfl hne
    have hk_b : d_b.stableKey = (3, ℓ, [b₀], p) := hrel_b.1.symm
    have hcs_b : d_b.cycleSet = Α_c := hrel_b.2.2.2.symm
    have hn_b := Option.rel_none_left hrel_b.2.2.1
    rw [d_b.eq_of_stableKey hk_b, hn_b, hcs_b] at hd_b
    obtain ⟨b_b', ts_b', f_b₀', rfl⟩ := Value.reservedDescriptor_cyclicResBorrow hd_b
    exact ⟨π_b', b_b', f_b₀', d_b.contract, p, ts_b', hb', htype ht, .transRule hrel_b.2.1 hf⟩
  · intro π ℓ Α_c b₀ β f₀ f p ts hr
    have hne := habsent hr rfl
    obtain ⟨π₀, v₀, d₀, hr₀, hd₀, hrel⟩ := hback hr rfl
    have hk : d₀.stableKey = (3, ℓ, [b₀], p) := hrel.1
    have hcs : d₀.cycleSet = Α_c := hrel.2.2.2
    have hn := Option.rel_none_right hrel.2.2.1
    rw [d₀.eq_of_stableKey hk, hn, hcs] at hd₀
    obtain ⟨β₀, ts₀, f₀', rfl⟩ := Value.reservedDescriptor_cyclicResBorrow hd₀
    obtain ⟨π_l, vis, b_l, f_l, ts_l, current, hl, ht, hf⟩ := hpairs.crbToCrl hr₀
    obtain ⟨π_l', v_l, d_l, hl', hd_l, hrel_l⟩ := hforward hl rfl hne
    have hk_l : d_l.stableKey = (2, ℓ, [b₀], f_l) := hrel_l.1.symm
    have hcs_l : d_l.cycleSet = Α_c := hrel_l.2.2.2.symm
    obtain ⟨c', hc', htype⟩ := Option.rel_some_left hrel_l.2.2.1
    rw [d_l.eq_of_stableKey hk_l, hc', hcs_l] at hd_l
    obtain ⟨vis', b_l', ts_l', rfl, hcontract⟩ := Value.reservedDescriptor_cyclicResLoan hd_l
    exact ⟨π_l', vis', b_l', f_l, ts_l', c', hl', htype ht, .transRule hrel.2.1 hf⟩

end BorrowCheck.LLBCA

end
