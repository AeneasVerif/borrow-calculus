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

/-- Proof-only (m3, the dead-borrow site): `τ` reads, at a prefix of `R` through structural heads,
    a mutable borrow type whose lifetime is dead in `Γ` — the target of a
    Subtype-MutableBorrow-Dead-Right step, the analogue of a `⊥` (its source is forgettable). -/
def Ty.DeadSiteAlong (Γ : LftCtx) (τ : Ty) (R : PathElems) : Prop :=
  ∃ (Q R₂ : PathElems) (α : Option Lifetime) (P C : Ty), R = Q ++ R₂ ∧
    Ty.StructAt τ Q (.mutBorrow α P C) ∧ LftDead Γ α

/-- Proof-only (m3): `τ` reads a `⊥` at a prefix of `R` (without the compatibility of
    `Ty.BotPrefix` at `R` itself). -/
def Ty.BotAlong (τ : Ty) (R : PathElems) : Prop :=
  ∃ (Q R₂ : PathElems) (B : Ty), R = Q ++ R₂ ∧ Ty.StructAt τ Q (.bot B)

/-- Below a dead lifetime only dead lifetimes (or itself): Lft-Assum never ends at a dead one. -/
theorem LftLe.dead_of_dead_right_m3w2 {Γ : LftCtx} {a b : Option Lifetime} (h : LftLe Γ a b)
    (hb : LftDead Γ b) : LftDead Γ a := by
  have key : LftDead Γ a ∨ a = b := by
    induction h using LftLe.rec with
    | refl => exact .inr rfl
    | @assum x y hc =>
        exfalso
        cases hb with
        | dead he hn =>
            cases he
            exact hn (Γ.liveValid _ hc).2
        | emptyDead he => cases he
    | trans _ _ ih₁ ih₂ =>
        rcases ih₂ hb with hc | rfl
        · rcases ih₁ hc with ha | rfl
          · exact .inl ha
          · exact .inl hc
        · exact ih₁ hb
    | deadLe ha => exact .inl ha
  rcases key with ha | rfl
  · exact ha
  · exact hb

/-- A `⊥` source is below a structural-or-`⊥` target only by Subtype-Refl, Subtype-Bot, or (a
    dead-borrow site) Subtype-MutableBorrow-Dead-Right. -/
theorem SubtypeTF.bot_left_of_structOrBot {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {A τu : Ty} (h : SubtypeTF D Δ Γ Α (.bot A) τu)
    (hs : τu.StructHead ∨ ∃ B, τu = .bot B) :
    (∃ B, τu = .bot B ∧ (B = A ∨ Compat D B (.bot A))) ∨
      ∃ (α : Option Lifetime) (P C : Ty), τu = .mutBorrow α P C ∧ LftDead Γ α := by
  cases h with
  | refl he => exact .inl ⟨A, he.symm, .inl rfl⟩
  | bot h0 h1 _ hc _ =>
      subst h1
      exact .inl ⟨_, rfl, .inr (h0 ▸ hc)⟩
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
  | mutBorrowDeadRight h1 hd _ _ _ => exact .inr ⟨_, _, _, h1, hd⟩
  | shrBorrowDeadRight h1 =>
      subst h1
      rcases hs with hs | ⟨B, hB⟩
      · exact hs.elim
      · cases hB
  | _ => simp_all

/-- A dead mutable borrow source is below a structural-or-`⊥` target at a dead mutable borrow
    (Subtype-Refl, Subtype-MutableBorrow with `LftGe` at a dead source, Dead-Right) or at a `⊥`
    (Subtype-Bot). -/
theorem SubtypeTF.deadBorrow_left_of_structOrBot {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {α : Option Lifetime} {P C τu : Ty}
    (h : SubtypeTF D Δ Γ Α (.mutBorrow α P C) τu) (hα : LftDead Γ α)
    (hs : τu.StructHead ∨ ∃ B, τu = .bot B) :
    (∃ B, τu = .bot B) ∨
      ∃ (β : Option Lifetime) (P' C' : Ty), τu = .mutBorrow β P' C' ∧ LftDead Γ β := by
  cases h with
  | refl he => exact .inr ⟨α, P, C, he.symm, hα⟩
  | mutBorrow h0 h1 hge =>
      simp only [Ty.mutBorrow.injEq] at h0
      obtain ⟨e0, rfl, rfl⟩ := h0
      have e0' := congrArg LftVar.toFree? e0
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
      subst e0' h1
      exact .inr ⟨_, _, _, rfl, hge.dead_of_dead_right_m3w2 hα⟩
  | bot _ h1 => exact .inl ⟨_, h1⟩
  | mutBorrowDeadRight h1 hd => exact .inr ⟨_, _, _, h1, hd⟩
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
  | shrBorrowDeadRight h1 =>
      subst h1
      rcases hs with hs | ⟨B, hB⟩
      · exact hs.elim
      · cases hB
  | _ => simp_all

/-- **Transmission of a `⊥` prefix through a trans-free subtyping** (m3: positively at a
    Dead-Right step, which gives the target a dead-borrow site). -/
theorem SubtypeTF.botPrefix_transmit {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {σ τ τ_b : Ty} {R : PathElems} (hσ : σ.WellFormed D Δ) (h : SubtypeTF D Δ Γ Α σ τ)
    (hb : σ.BotPrefix D R τ_b) (hs : τ.StructOrBotAlong R) :
    τ.BotPrefix D R τ_b ∨ τ.DeadSiteAlong Γ R := by
  obtain ⟨Q, R', A, rfl, hQ, hc⟩ := hb
  rcases SubtypeTF.structPath_inv hQ hσ h with
    ⟨τu, hτu, htf, -⟩ | ⟨Q₁, e, Q₂, τ₁, hQ₁, hτ₁, hn⟩ |
      ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQ, -, hτ₁, hdr, -⟩
  · rcases SubtypeTF.bot_left_of_structOrBot htf (hs Q τu (List.prefix_append Q R') hτu) with
      ⟨B, rfl, hB⟩ | ⟨α, P, C, rfl, hd⟩
    · refine .inl ⟨Q, R', B, rfl, hτu, fun hR => ?_⟩
      rcases hB with rfl | hB
      · exact hc hR
      · exact .trans hB (.bot rfl (hc hR))
    · exact .inr ⟨Q, R', α, P, C, rfl, hτu, hd⟩
  · rcases hs Q₁ τ₁ (by rw [hQ₁, List.append_assoc]; exact List.prefix_append _ _) hτ₁ with
      hh | ⟨B, rfl⟩
    · exact (hn hh).elim
    · exact .inl ⟨Q₁, e :: Q₂ ++ R', B, by rw [hQ₁, List.append_assoc], hτ₁,
        fun he => by simp at he⟩
  · exact .inr ⟨Q₁, .deref :: Q₂ ++ R', β, τ'_p, τ'_c, by rw [hQ, List.append_assoc], hτ₁,
      hdr⟩

/-- `SubtypeTF.botPrefix_transmit` from a `Subtype`. -/
theorem Subtype.botPrefix_transmit {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {σ τ τ_b : Ty} {R : PathElems} (hσ : σ.WellFormed D Δ)
    (h : Subtype D Δ Γ Α σ τ) (hb : σ.BotPrefix D R τ_b) (hs : τ.StructOrBotAlong R) :
    τ.BotPrefix D R τ_b ∨ τ.DeadSiteAlong Γ R :=
  (h.toTransFree hD hσ).botPrefix_transmit hσ hb hs

/-- **Transmission of a dead-borrow site through a trans-free subtyping** (m3): it reaches a dead
    mutable borrow or a `⊥` of the target at a prefix. -/
theorem SubtypeTF.deadSite_transmit {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {σ τ : Ty} {R : PathElems} (hσ : σ.WellFormed D Δ) (h : SubtypeTF D Δ Γ Α σ τ)
    (hb : σ.DeadSiteAlong Γ R) (hs : τ.StructOrBotAlong R) :
    τ.DeadSiteAlong Γ R ∨ τ.BotAlong R := by
  obtain ⟨Q, R', α, P, C, rfl, hQ, hd⟩ := hb
  rcases SubtypeTF.structPath_inv hQ hσ h with
    ⟨τu, hτu, htf, -⟩ | ⟨Q₁, e, Q₂, τ₁, hQ₁, hτ₁, hn⟩ |
      ⟨Q₁, Q₂, α', β, τ_p, τ_c, τ'_p, τ'_c, hQ, -, hτ₁, hdr, -⟩
  · rcases SubtypeTF.deadBorrow_left_of_structOrBot htf hd
        (hs Q τu (List.prefix_append Q R') hτu) with ⟨B, rfl⟩ | ⟨β, P', C', rfl, hβ⟩
    · exact .inr ⟨Q, R', B, rfl, hτu⟩
    · exact .inl ⟨Q, R', β, P', C', rfl, hτu, hβ⟩
  · rcases hs Q₁ τ₁ (by rw [hQ₁, List.append_assoc]; exact List.prefix_append _ _) hτ₁ with
      hh | ⟨B, rfl⟩
    · exact (hn hh).elim
    · exact .inr ⟨Q₁, e :: Q₂ ++ R', B, by rw [hQ₁, List.append_assoc], hτ₁⟩
  · exact .inl ⟨Q₁, .deref :: Q₂ ++ R', β, τ'_p, τ'_c, by rw [hQ, List.append_assoc], hτ₁,
      hdr⟩

/-- A `⊥` reached at a prefix is transmitted to a `⊥` or a dead-borrow site at a prefix. -/
theorem SubtypeTF.botAlong_transmit {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {σ τ : Ty} {R : PathElems} (hσ : σ.WellFormed D Δ) (h : SubtypeTF D Δ Γ Α σ τ)
    (hb : σ.BotAlong R) (hs : τ.StructOrBotAlong R) :
    τ.BotAlong R ∨ τ.DeadSiteAlong Γ R := by
  obtain ⟨Q, R', A, rfl, hQ⟩ := hb
  rcases h.botPrefix_transmit (τ_b := A) hσ ⟨Q, R', A, rfl, hQ, fun _ => .symm (.bot rfl (.reflOld rfl))⟩ hs with
    ⟨Q₁, R₁, B, hR, hτ, -⟩ | hsite
  · exact .inl ⟨Q₁, R₁, B, hR, hτ⟩
  · exact .inr hsite

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

end BorrowCheck.LLBCA

end
