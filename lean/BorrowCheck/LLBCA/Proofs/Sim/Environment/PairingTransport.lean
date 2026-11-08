module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A physical current whose BC image lowers a retained CRL current remains
    forgettable. The forgettability index is inert at `inside = true`, so the
    current may be well formed at any index. -/
theorem Env.WellFormed.forgettable_of_crlCurrent_subtype
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {allowDead allowTarget : Bool}
    (h : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c Α_w : BC.LftSet} {β₀ β : Lifetime}
    {τ_f : BC.Value} {τ_s : List BC.Value} {source target : Value}
    (hr : EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s source))
    (hw : target.WellFormed D Δ Γ Α_w allowTarget)
    {Γv : BC.LftCtx} (hval : target.AllValidLifetimes Γv)
    (hs : BC.Subtype D Δ.toBC Γ ∅ target.toBC source.toBC)
    (hcl : BC.Ctx.Le (Env.wfCtx Γ Ω) Γ) :
    Forgettable D Δ Γ ∅ true target := by
  obtain ⟨Α, hloan⟩ := h.wellFormed_read_wfCtx hr
  have hf := (hloan.2.2.2.2.1.toBC hloan.2.2.2.1).mono hcl
  exact Forgettable.of_toBC_inside h.declsWf hw hval rfl
    (BC.Forgettable.of_subtypeRecCS hs hf)

/-- A technical projection of the four frozen reserved-pair fields, used only
    to factor identical read-relocation proofs. It adds no semantic premise. -/
structure Env.ReservedPairs (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop where
  rlToRb : ∀ {π_l : Path} {res vis : Bool} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {β_l α_l : Option Lifetime}
      {p_l f_l : BC.Value} {ts_l : List BC.Value} {v_c : Value},
    EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l v_c vis β₀ β_l f_l ts_l) →
    ∃ π_b res_b α_b β_b p_b f_b₀ f_b ts_b,
      EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b₀ f_b) ∧
      BC.Subtype D Δ.toBC Γ ∅ p_l p_b ∧ BC.Subtype D Δ.toBC Γ ∅ f_b f_l
  rbToRl : ∀ {π_b : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
      {β_b : Option Lifetime} {p_b f_b₀ f_b : BC.Value} {ts_b : List BC.Value},
    EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b₀ f_b) →
    ∃ π_l res vis α_l β_l p_l f_l ts_l v_c,
      EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l v_c vis β₀ β_l f_l ts_l) ∧
      BC.Subtype D Δ.toBC Γ ∅ p_l p_b ∧ BC.Subtype D Δ.toBC Γ ∅ f_b f_l
  crlToCrb : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime}
      {f_l : BC.Value} {ts_l : List BC.Value} {v_c : Value},
    EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l v_c) →
    ∃ π_b β_b f_b₀ f_b p ts_b,
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b) ∧
      HasType D Δ Γ ∅ v_c p ∧ BC.Subtype D Δ.toBC Γ ∅ f_b f_l
  crbToCrl : ∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β_b : Option Lifetime}
      {f_b₀ f_b p : BC.Value} {ts_b : List BC.Value},
    EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b) →
    ∃ π_l vis β_l f_l ts_l v_c,
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l v_c) ∧
      HasType D Δ Γ ∅ v_c p ∧ BC.Subtype D Δ.toBC Γ ∅ f_b f_l

theorem Env.WellFormed.reservedPairs_wfCtx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {ad : Bool} (h : Ω.WellFormed D Δ Γ ad) :
    Ω.ReservedPairs D Δ (Env.wfCtx Γ Ω) :=
  ⟨h.rlToRbH, h.rbToRlH, h.crlToCrbH, h.crbToCrlH⟩

/-- `Env.WellFormed.reservedPairs_wfCtx` in `Γ ∪ {hidden(Ω), ∅}`. Read off the body of
    `Env.wfCtx` (`Env.wfCtx_eq_extend`). -/
theorem Env.WellFormed.reservedPairs {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {ad : Bool} (h : Ω.WellFormed D Δ Γ ad) :
    Ω.ReservedPairs D Δ (Γ.extend Ω.hidden []) :=
  Env.wfCtx_eq_extend Γ Ω ▸ h.reservedPairs_wfCtx

theorem Env.ReservedPairs.relocate {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Ω.ReservedPairs D Δ Γ)
    (hb : ∀ {π v}, (v.loanId ≠ none ∨ v.mutBorrowId ≠ none) →
      EnvRead Ω' π v → ∃ π₀, EnvRead Ω π₀ v)
    (hf : ∀ {π v}, (v.loanId ≠ none ∨ v.mutBorrowId ≠ none) →
      EnvRead Ω π v → ∃ π₀, EnvRead Ω' π₀ v) :
    Ω'.ReservedPairs D Δ Γ := by
  constructor
  · intro π res vis ℓ α₀ β₀ β α p f ts c hr
    obtain ⟨π₀, hr₀⟩ := hb (by simp [Value.loanId]) hr
    obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b₀, f_b, ts_b, hbr, hp, hff⟩ := h.rlToRb hr₀
    obtain ⟨π_b', hbr'⟩ := hf (by simp [Value.mutBorrowId]) hbr
    exact ⟨π_b', res_b, α_b, β_b, p_b, f_b₀, f_b, ts_b, hbr', hp, hff⟩
  · intro π res_b ℓ α₀ α β₀ β p f₀ f ts hr
    obtain ⟨π₀, hr₀⟩ := hb (by simp [Value.mutBorrowId]) hr
    obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hlr, hp, hff⟩ := h.rbToRl hr₀
    obtain ⟨π_l', hlr'⟩ := hf (by simp [Value.loanId]) hlr
    exact ⟨π_l', res, vis, α_l, β_l, p_l, f_l, ts_l, c, hlr', hp, hff⟩
  · intro π vis ℓ Α_c β₀ β f ts c hr
    obtain ⟨π₀, hr₀⟩ := hb (by simp [Value.loanId]) hr
    obtain ⟨π_b, β_b, f_b₀, f_b, p, ts_b, hbr, hp, hff⟩ := h.crlToCrb hr₀
    obtain ⟨π_b', hbr'⟩ := hf (by simp [Value.mutBorrowId]) hbr
    exact ⟨π_b', β_b, f_b₀, f_b, p, ts_b, hbr', hp, hff⟩
  · intro π ℓ Α_c β₀ β f₀ f p ts hr
    obtain ⟨π₀, hr₀⟩ := hb (by simp [Value.mutBorrowId]) hr
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hlr, hp, hff⟩ := h.crbToCrl hr₀
    obtain ⟨π_l', hlr'⟩ := hf (by simp [Value.loanId]) hlr
    exact ⟨π_l', vis, β_l, f_l, ts_l, c, hlr', hp, hff⟩

end BorrowCheck.LLBCA

end
