module

public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture
public import BorrowCheck.BC.Proofs.HR.WellFormedV

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem strong_sequence_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed) (hs : subtypeSequence D Δ Γ Α τ ts)
    (hw : τ.WellFormedRec D Δ.toBC) (hts : ∀ t ∈ ts, t.WellFormedRec D Δ.toBC) :
    ∀ t ∈ ts, t.WellFormedRec D Δ.toBC ∧ BC.Compat D τ t := by
  induction ts generalizing τ with
  | nil => simp
  | cons t ts ih =>
      have ht := hts t List.mem_cons_self
      have hc := hs.1.toCompatRec hD hw
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨ht, hc⟩
      · obtain ⟨hu, hcu⟩ := ih hs.2 ht (fun x hx => hts x (List.mem_cons_of_mem _ hx)) u hu
        exact ⟨hu, hc.trans hcu⟩

mutual

theorem Value.WellFormed.weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) (hD : D.WellFormed) :
    v.WeakWellFormed D Δ := by
  cases v with
  | lit q lv => trivial
  | ifThenElse s b v τ_i_0 τ =>
      exact ⟨h.1.weak hD, h.2.1, h.2.2.1, h.2.2.2.1.toCompatRec hD h.2.2.2.2, h.2.2.2.2⟩
  | var a v =>
      obtain ⟨τ, hl, hv, ht, hf, hw, hforget⟩ := h
      exact ⟨τ, hl, hw, BC.Subtype.toCompatRec hD ht hv.toBC, hv.weak hD⟩
  | tuple vs => exact Values.WellFormed.weak (vs := vs) h hD
  | mutLoan vis ℓ α₀ α tf ts =>
      exact ⟨h.2.2.2.1, strong_sequence_weak hD h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  | mutBorrow ℓ α₀ α tp₀ tp v =>
      exact ⟨h.2.1, h.2.2.2.1.weak hD, h.2.2.2.2,
        BC.Subtype.toCompatRec hD h.2.2.1 h.2.2.2.2, (h.2.2.1.wellFormedRec_iff hD).mp h.2.2.2.2⟩
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc =>
      obtain ⟨hc, _, hp, hcur, hsub, hshr, hc₀⟩ := h
      exact ⟨hc, hp, hcur, BC.Subtype.toCompatRec hD hsub hp, (hsub.wellFormedRec_iff hD).mp hp,
        hshr.toCompatRec hD hc₀, hc₀⟩
  | cyclicMutLoan vis ℓ Α_c α tf ts =>
      exact ⟨h.2.2.2.1, strong_sequence_weak hD h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      obtain ⟨hc, _, hty, hv, hp, hcur, hsub, hshr, hc₀⟩ := h
      exact ⟨hc, BC.Subtype.toCompatRec hD hty hv.toBC,
        hv.weak hD, hp, hcur, BC.Subtype.toCompatRec hD hsub hp, (hsub.wellFormedRec_iff hD).mp hp,
        hshr.toCompatRec hD hc₀, hc₀⟩
  | virtualMutLoan α₀ α v tf ts =>
      exact ⟨h.1.weak hD, BC.Subtype.toCompatRec hD h.2.2.1 h.1.toBC,
        h.2.2.2.2.2.1, strong_sequence_weak hD h.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩
  | fakeMutLoan α v => exact Value.WellFormed.weak (v := v) h hD
  | fnPtr f τs τ_fn τ_fn_0 =>
      obtain ⟨hpin, hw₀, -⟩ := h.fnPtr_pin
      obtain ⟨f_d, hf, hlτ, ⟨n, -, -, -, -, κs, -, hsub, -⟩, hwfτ_fn, hwfτ, -⟩ := h
      have hc₀ := hpin.toCompatRec hD hw₀
      exact ⟨hwfτ, hwfτ_fn, f_d, hf, ⟨n, κs, (hsub.toCompatRec_target hD hw₀).trans hc₀⟩, hlτ,
        hc₀, hw₀⟩
  | shrLoan vis ℓ α v => exact h.2.weak hD
  | shrBorrow ℓ α₀ τ₀ α τ =>
      exact ⟨h.2.1.toCompatRec hD h.2.2.1, h.2.2.1, h.2.2.2⟩
  | deadShrBorrow α τ₀ τ => exact ⟨h.2.1, h.2.2.1.toCompatRec hD h.2.2.2, h.2.2.2⟩
  | resLoan =>
      obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := h
      exact ⟨hc.weak hD, hcp, hpf, hp, hf, strong_sequence_weak hD hs hf hts⟩
  | resBorrow =>
      obtain ⟨ha, hb, hab, hres, hs, hc, hpin, hp, hf, hts⟩ := h
      have hlatest := (subtypeSequence.baseToLatest hs).toCompatRec hD hp
      exact ⟨hlatest.trans hc, hp, hf, BC.Subtype.toCompatRec hD hpin hf,
        (hpin.wellFormedRec_iff hD).mp hf, strong_sequence_weak hD hs hp hts⟩
  | activatedResLoan =>
      exact ⟨h.2.1, h.2.2.1.weak hD, BC.Subtype.toCompatRec hD h.2.2.2 h.2.2.1.toBC⟩
  | activatedResBorrow =>
      exact ⟨h.1, h.2.1.weak hD, BC.Subtype.toCompatRec hD h.2.2 h.2.1.toBC⟩
  | cyclicResLoan =>
      exact ⟨h.2.2.2.1.weak hD, h.2.2.2.2.2.1,
        strong_sequence_weak hD h.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩
  | cyclicResBorrow =>
      obtain ⟨hβ, hcover, hc, hpin, hs, hf, hp, hts⟩ := h
      have hlatest := (subtypeSequence.baseToLatest hs).toCompatRec hD hp
      exact ⟨hc.trans hlatest.symm, hf, BC.Subtype.toCompatRec hD hpin hf,
        (hpin.wellFormedRec_iff hD).mp hf, hp, strong_sequence_weak hD hs hp hts⟩
  | box v => exact Value.WellFormed.weak (v := v) h hD
  | adt T n cons αs ts vs =>
      obtain ⟨⟨Td, hd, hshape, hα, ht, hn, hf⟩, hvs, hh⟩ := h
      refine ⟨⟨Td, hd, hshape, hα, ht, hn, ?_⟩, hvs.weak hD, hh⟩
      dsimp only
      intro fields he
      have hfields := hf fields he
      exact ⟨hfields.1, hfields.2.1⟩
  | bot ov τ =>
      cases ov with
      | none => exact h
      | some v => exact ⟨h.2.1, h.2.2.1.weak hD, h.2.2.2⟩
termination_by sizeOf v

theorem Values.WellFormed.weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead) (hD : D.WellFormed) :
    Values.WeakWellFormed D Δ vs := by
  cases vs with
  | nil => trivial
  | cons v vs => exact ⟨h.1.weak hD, h.2.weak hD⟩
termination_by sizeOf vs

end

/-- Strong environment well-formedness supplies all weak cross-value links,
    including compatibility for each pair of actual reserved reads. -/
theorem Env.WellFormed.weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {allowDead : Bool} (h : Ω.WellFormed D Δ Γ allowDead) :
    Ω.WeakWellFormed D Δ Γ := by
  have hbindings : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ :=
    fun p hp => (h.bindingsWf p hp).weak h.declsWf
  refine ⟨h.declsWf, h.tyVarsWf, hbindings, h.loanUnique, h.borrowUnique,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; rename_i hl
    obtain ⟨π_b, β₀, β, p₀, p, c, hb, hrel⟩ := h.mlToMb hl
    exact ⟨π_b, β₀, β, p₀, p, c, hb,
      (hrel.2.toCompatRec h.declsWf (hb.weak_value hbindings).2.2.1).symm⟩
  · intros; rename_i hb
    obtain ⟨π_l, vis, α₀, α, f, ts, hl, hrel⟩ := h.mbToMl hb
    exact ⟨π_l, vis, α₀, α, f, ts, hl,
      (hrel.2.toCompatRec h.declsWf (hb.weak_value hbindings).2.2.1).symm⟩
  · intros; rename_i hl
    obtain ⟨π_b, β, p₀, p, c₀, c, vc, hb, ht⟩ := h.cmlToCmb hl
    exact ⟨π_b, β, p₀, p, c₀, c, vc, hb,
      BC.Subtype.toCompatRec h.declsWf ht (hb.weak_value hbindings).2.2.1.toBC⟩
  · intros; rename_i hb
    obtain ⟨π_l, vis, α, f, ts, hl, ht⟩ := h.cmbToCml hb
    exact ⟨π_l, vis, α, f, ts, hl,
      BC.Subtype.toCompatRec h.declsWf ht (hb.weak_value hbindings).2.2.1.toBC⟩
  · intros; rename_i hl hb
    obtain ⟨π_b, res_b, α, β, p, f₀, f, ts, hb₀, hp, hf⟩ := h.rlToRb hl
    have hpath := h.borrowUnique hb hb₀ rfl rfl
    rw [hpath] at hb₀
    have he := hb.det hb₀
    cases he
    exact (hf.toCompatRec h.declsWf (hb.weak_value hbindings).2.2.1).symm
  · intros; rename_i hl hb
    obtain ⟨π_b, β, f₀, f, p, ts, hb₀, ht, hf⟩ := h.crlToCrb hl
    have hpath := h.borrowUnique hb hb₀ rfl rfl
    rw [hpath] at hb₀
    have he := hb.det hb₀
    cases he
    exact (hf.toCompatRec h.declsWf (hb.weak_value hbindings).2.1).symm

/-- The BC image of a well-formed LLBCα value with valid lifetimes is well
    formed outside its layout annotations (`BC.Value.WellFormedV`). Full local
    closedness may fail: layout annotations are only constrained up to
    compatibility. -/
theorem Value.WellFormed.toBC_V {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v : Value} (hD : D.WellFormed)
    (hw : v.WellFormed D Δ Γ Α allow) (hv : Value.AllValidLifetimes Γ' v) :
    BC.Value.WellFormedV D Δ.toBC v.toBC :=
  ⟨(toBC_allLive (hw.weak hD) hv rfl).toLCv, hw.toBC⟩

/-- The BC image of a well-formed value with valid lifetimes is closed outside
    its layout annotations. -/
theorem Value.toBC_LCv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hal : v.AllValidLifetimes Γ') :
    v.toBC.LCv [] :=
  (toBC_allLive (hwf.weak hD) hal rfl).toLCv

/-- An LLBCα lifetime, coerced to a BC lifetime variable, is locally closed. -/
theorem lftVar_LC_coe (a : Option Lifetime) (A : List Nat) :
    BC.LftVar.LC A (a : Option BC.LftVar) := by
  cases a with
  | none => trivial
  | some _ => trivial

end BorrowCheck.LLBCA

end
