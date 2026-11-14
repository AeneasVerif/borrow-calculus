module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.StoredFullWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HeaderForms

@[expose] public section

namespace BorrowCheck.BC

/-! # The `⊥` of a header current reaches the promise (proof layer)

`reports/bc3-hcs-design-v17.md` R27.7.1 item 2; `reports/bc3-w2-p1-bhf.md` checkpoint 3. Proof-only.

A `⊥` of a source type at a structural path is transmitted through a (trans-free) subtyping to a
`⊥` at a prefix of that path of the target (`BC.Ty.BotPrefix`), as long as the target reads a
structural head or a `⊥` at every prefix of the path (`BC.Ty.StructOrBotAlong`): Subtype-Refl and
Subtype-Bot are the only rules with a `⊥` source and a `⊥` or structural target. Applied twice
(`C ≤ P` for a good header, `P ≤ τ_p` from header typing) it gives `τ_p.BotPrefix`. -/

/-- At every prefix of `R` that `τ` reads through structural heads, `τ` has a structural head or a
    `⊥`: no loan, ADT header, symbolic value, reserved form or literal on the way. -/
def Ty.StructOrBotAlong (τ : Ty) (R : PathElems) : Prop :=
  ∀ Q τ₁, Q <+: R → Ty.StructAt τ Q τ₁ → τ₁.StructHead ∨ ∃ B, τ₁ = .bot B

/-- TODO(merge-v?): `SubtypeTF.bot_left_of_structOrBot` at Subtype-MutableBorrow-Dead-Right and
    Subtype-SharedBorrow-Dead-Right (new upstream rules): a `⊥ A` source below a dead borrow type.
    Verdict: FALSE as stated (`⊥ A ≤ &α mut (P | C)` at a dead `α` by Dead-Right, with
    `Forgettable-Bot`; the target is a structural head and no `⊥`). Owed: the consumers
    (`SubtypeTF.botPrefix_transmit`) must exclude, or take as a site, a dead borrow type on the
    path (as `BotPrefix.lean`'s `botPrefix_deadRight_residue`). -/
theorem SubtypeTF.bot_left_deadRight_residue {D : DeclCtx} {Γ : LftCtx} {A τu : Ty}
    (hτu : (∃ (α : Option Lifetime) (P C : Ty), τu = .mutBorrow α P C ∧ LftDead Γ α) ∨
      ∃ (α : Option Lifetime) (τ : Ty), τu = .shrBorrow α τ ∧ LftDead Γ α) :
    ∃ B, τu = .bot B ∧ (B = A ∨ Compat D B (.bot A)) := by
  sorry

/-- TODO(merge-v?): `SubtypeTF.botPrefix_transmit` at the third outcome of
    `SubtypeTF.structPath_inv` (`SubtypeTF.DeadRightAlong`: a borrow of the source crossed by the
    path is related to the target's only by a Dead-Right step). Verdict: FALSE as stated, for the
    reason of `SubtypeTF.bot_left_deadRight_residue` (the target's dead borrow type is a
    structural head, and no `⊥` need lie on the path). -/
theorem SubtypeTF.botPrefix_deadRightAlong_residue {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {σ τ τ_b : Ty} {Q R' : PathElems}
    (hdr : SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q) (hs : τ.StructOrBotAlong (Q ++ R')) :
    τ.BotPrefix D (Q ++ R') τ_b := by
  sorry

/-- A `⊥` source is below a structural-or-`⊥` target only by Subtype-Refl or Subtype-Bot. -/
theorem SubtypeTF.bot_left_of_structOrBot {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {A τu : Ty} (h : SubtypeTF D Δ Γ Α (.bot A) τu)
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
  | mutBorrowDeadRight h1 hd _ _ _ =>
      exact SubtypeTF.bot_left_deadRight_residue (.inl ⟨_, _, _, h1, hd⟩)
  | shrBorrowDeadRight h1 hd _ _ =>
      exact SubtypeTF.bot_left_deadRight_residue (.inr ⟨_, _, h1, hd⟩)
  | _ => simp_all

/-- **Transmission of a `⊥` prefix through a trans-free subtyping.** -/
theorem SubtypeTF.botPrefix_transmit {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {σ τ τ_b : Ty} {R : PathElems} (hσ : σ.WellFormed D Δ) (h : SubtypeTF D Δ Γ Α σ τ)
    (hb : σ.BotPrefix D R τ_b) (hs : τ.StructOrBotAlong R) : τ.BotPrefix D R τ_b := by
  obtain ⟨Q, R', A, rfl, hQ, hc⟩ := hb
  rcases SubtypeTF.structPath_inv hQ hσ h with
    ⟨τu, hτu, htf, -⟩ | ⟨Q₁, e, Q₂, τ₁, hQ₁, hτ₁, hn⟩ | hdr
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
  · exact SubtypeTF.botPrefix_deadRightAlong_residue hdr hs

/-- `SubtypeTF.botPrefix_transmit` from a `Subtype`. -/
theorem Subtype.botPrefix_transmit {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {σ τ τ_b : Ty} {R : PathElems} (hσ : σ.WellFormed D Δ)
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
    {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option Lifetime} {P C A τ_b : BC.Ty}
    {R : BC.PathElems} (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hh : Ω.BCHeaderAt D π_b β P C)
    (hC : BC.Ty.StructAt C R (.bot A)) (hcA : BC.Compat D A (.bot τ_b))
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
