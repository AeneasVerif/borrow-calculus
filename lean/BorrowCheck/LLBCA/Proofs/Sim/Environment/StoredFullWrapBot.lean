module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.StoredFullWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HeaderForms

@[expose] public section

namespace BorrowCheck.BC

/-! # The `⊥` of a header current reaches the promise (proof layer)

`reports/bc3-hcs-design-v17.md` R27.7.1 item 2; `reports/bc3-w2-p1-bhf.md` checkpoint 3. Proof-only.

A `⊥` of a source type at a structural path is transmitted through a (trans-free) subtyping to a
`⊥` at a prefix of that path of the target (`BC.Value.BotPrefix`), as long as the target reads a
structural head or a `⊥` at every prefix of the path (`BC.Value.StructOrBotAlong`): Subtype-Refl and
Subtype-Bot are the only rules with a `⊥` source and a `⊥` or structural target. Applied twice
(`C ≤ P` for a good header, `P ≤ τ_p` from header typing) it gives `τ_p.BotPrefix`. -/

/-- At every prefix of `R` that `τ` reads through structural heads, `τ` has a structural head or a
    `⊥`: no loan, ADT header, symbolic value, reserved form or literal on the way. -/
def Value.StructOrBotAlong (τ : Value) (R : PathElems) : Prop :=
  ∀ Q τ₁, Q <+: R → Value.StructAt τ Q τ₁ → τ₁.StructHead ∨ ∃ B, τ₁ = .bot B

/-- A `⊥` source is below a structural-or-`⊥` target only by Subtype-Refl or Subtype-Bot. -/
theorem SubtypeTF.bot_left_of_structOrBot {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {A τu : Value} (h : SubtypeTF D Δ Γ Α (.bot A) τu)
    (hs : τu.StructHead ∨ ∃ B, τu = .bot B) :
    ∃ B, τu = .bot B ∧ (B = A ∨ Compat D B (.bot A)) := by
  cases h with
  | refl he => exact ⟨A, he.symm, .inl rfl⟩
  | bot h0 h1 _ hc _ =>
      subst h1
      exact ⟨_, rfl, .inr (h0 ▸ hc)⟩
  | mutLoanRightForget _ h1 =>
      subst h1
      rcases hs with hs | ⟨B, hB⟩
      · exact hs.elim
      · cases hB
  | mutLoanRight _ h1 =>
      subst h1
      rcases hs with hs | ⟨B, hB⟩
      · exact hs.elim
      · cases hB
  | shrLoanRight _ h1 =>
      subst h1
      rcases hs with hs | ⟨B, hB⟩
      · exact hs.elim
      · cases hB
  | resLoanRight h1 =>
      subst h1
      rcases hs with hs | ⟨B, hB⟩
      · exact hs.elim
      · cases hB
  | resBorrowRight h1 =>
      subst h1
      rcases hs with hs | ⟨B, hB⟩
      · exact hs.elim
      · cases hB
  | _ => simp_all

/-- **Transmission of a `⊥` prefix through a trans-free subtyping.** -/
theorem SubtypeTF.botPrefix_transmit {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {σ τ τ_b : Value} {R : PathElems} (hσ : σ.WellFormed D Δ) (h : SubtypeTF D Δ Γ Α σ τ)
    (hb : σ.BotPrefix D R τ_b) (hs : τ.StructOrBotAlong R) : τ.BotPrefix D R τ_b := by
  obtain ⟨Q, R', A, rfl, hQ, hc⟩ := hb
  rcases SubtypeTF.structPath_inv hQ hσ h with ⟨τu, hτu, htf, -⟩ | ⟨Q₁, e, Q₂, τ₁, hQ₁, hτ₁, hn⟩
  · obtain ⟨B, rfl, hB⟩ := SubtypeTF.bot_left_of_structOrBot htf
      (hs Q τu (List.prefix_append Q R') hτu)
    refine ⟨Q, R', B, rfl, hτu, fun hR => ?_⟩
    rcases hB with rfl | hB
    · exact hc hR
    · exact .trans hB (.bot rfl (hc hR))
  · rcases hs Q₁ τ₁ (by rw [hQ₁, List.append_assoc]; exact List.prefix_append _ _) hτ₁ with
      hh | ⟨B, rfl⟩
    · exact (hn hh).elim
    · exact ⟨Q₁, e :: Q₂ ++ R', B, by rw [hQ₁, List.append_assoc], hτ₁,
        fun he => by simp at he⟩

/-- `SubtypeTF.botPrefix_transmit` from a `Subtype`. -/
theorem Subtype.botPrefix_transmit {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {σ τ τ_b : Value} {R : PathElems} (hσ : σ.WellFormed D Δ)
    (h : Subtype D Δ Γ Α σ τ) (hb : σ.BotPrefix D R τ_b) (hs : τ.StructOrBotAlong R) :
    τ.BotPrefix D R τ_b :=
  (h.toTransFree hD hσ).botPrefix_transmit hσ hb hs

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- **`hbot` from header typing** (R27.7.1 item 2). The WRAP lands at a `⊥ A` of the header current
    `C` along `R`, with `Compat A (⊥ τ_b)` (`Env.WrapStepAtDepthF`). If the header is good, Subtype
    transmits the `⊥` to the promise `P` and then, by header typing (`P ≤ τ_p`, `Env.headerTyping`),
    to the borrow's own promise `τ_p`, provided `P` and `τ_p` read structural heads or `⊥` along
    `R`. -/
theorem Env.hbot_of_headerTyping {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ad : Bool} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {w : Value} {β : Option Lifetime} {P C A τ_b : BC.Value}
    {R : BC.PathElems} (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hh : Ω.BCHeaderAt D π_b β P C)
    (hC : BC.Value.StructAt C R (.bot A)) (hcA : BC.Compat D A (.bot τ_b))
    (hwfC : C.WellFormed D Δ.toBC) (hwfP : P.WellFormed D Δ.toBC)
    (hsP : P.StructOrBotAlong R) (hsτ : τ_p.StructOrBotAlong R) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ C P → τ_p.BotPrefix D R τ_b := by
  intro hgood
  have hD := hwf.declsWf
  obtain ⟨-, -, -, hPτ⟩ := Env.headerTyping hwf hr hh
  have hbC : C.BotPrefix D R τ_b := ⟨R, [], A, by simp, hC, fun _ => hcA⟩
  exact BC.Subtype.botPrefix_transmit hD hwfP hPτ
    (BC.Subtype.botPrefix_transmit hD hwfC hgood hbC hsP) hsτ

end BorrowCheck.LLBCA

end
