module

public import BorrowCheck.LLBCA.Pin
public import BorrowCheck.LLBCA.Proofs.ReinstDead
public import BorrowCheck.LLBCA.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.LftDrop
public import BorrowCheck.BC.Proofs.LftMapTransport

@[expose] public section

/-!
# Facts on the pin of a function pointer (`doc/Proofs/llbca.typ`, Definition (pin))

Pin-level lemma statements of design PN (`reports/pn-spec.md` § 7). They are temporary
`sorry`s of WP-B′, closed by WP-C.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime)

/-- Ending the dead lifetimes keeps live lifetimes and drops the others. -/
theorem endLft_lftOptDrop (Γ : BC.LftCtx) (o : Option BC.Lifetime) :
    BC.LftOptDrop (BC.LftLive Γ) o (Γ.endLft o) := by
  by_cases hd : BC.LftDead Γ o
  · exact Or.inl (if_pos hd)
  · refine Or.inr ⟨if_neg hd, fun x hx => ?_⟩
    rw [show Γ.endLft o = o from if_neg hd] at hx
    subst hx
    exact by_contra fun hn => hd (BC.LftDead.some_iff.mpr hn)

/-- The direction `←` of `Pin.allowDead_iff`, which holds for any type arguments: ending the
    dead lifetimes of the instantiation only drops lifetimes of a callable signature
    (`BC.Value.CallableAt.ofLftDrop`; the pattern of `FnPtrSig.toPermissive`). -/
theorem Pin.toAllowDead_of_strict {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {f : String}
    {τs : List BC.Value} {τ : BC.Value}
    (h : Pin D Δ Γ f τs τ false) : Pin D Δ Γ f τs τ true := by
  obtain ⟨f_d, n, C, τs_k, τ_o, βs, κs, τs', hf, hτ, hfr, hκ, hlen', hre, hsub, hcall⟩ := h
  refine ⟨f_d, n, C, τs_k, τ_o, βs, κs, τs', hf, hτ, hfr, hκ, hlen', hre, hsub, ?_⟩
  simp only [Bool.false_eq_true, if_false, if_true] at hcall ⊢
  refine BC.Value.CallableAt.ofLftDrop _ (fun _ ha => ha) hcall
    (BC.FunDecl.sig_lftDrop f_d βs (by simp) (fun i hi hi' => ?_) (by simp)
      (fun i hi hi' => ?_))
  · simp only [List.getElem_map]
    exact endLft_lftOptDrop Γ.toLftCtx _
  · simp only [List.getElem_map]
    have hd := BC.Value.lftDrop_mapOptNoLayout (P := BC.LftLive Γ.toLftCtx)
      (g := fun α => α) (g' := fun α => if BC.LftDead Γ.toLftCtx α then none else α)
      (fun o => endLft_lftOptDrop Γ.toLftCtx o)
      (τs'[i]'(by simpa using hi))
    rw [BC.Value.mapOptLifetimesNoLayout_id] at hd
    simpa only [List.getElem_map, BC.Value.endDeadLifetimes] using hd

/-- A pin of a function pointer holds with the flag `true` (the direction `←` of
    `Pin.allowDead_iff`, which needs no validity of the type arguments). -/
theorem Pin.toAllowDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {f : String}
    {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool}
    (h : Pin D Δ Γ f τs τ allowDead) : Pin D Δ Γ f τs τ true := by
  cases allowDead with
  | true => exact h
  | false => exact Pin.toAllowDead_of_strict h

/-- **A pin survives `Reorg-FreshLifetime`** (spec § 6 PS-8): adding a fresh live lifetime,
    which occurs neither in the type arguments nor in the pinned type, keeps the pin. -/
theorem PinProt.addLive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_b : LftCtx} {f : String}
    {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool} {α : BC.Lifetime}
    (hfresh : Γ.toLftCtx.fresh α) (hfreshb : Γ_b.toLftCtx.fresh α) (hατs : ∀ τ_j ∈ τs, α ∉ τ_j.lifetimes)
    (hατ : α ∉ τ.lifetimes)
    (h : PinProt D Δ Γ Γ_b f τs τ allowDead) :
    PinProt D Δ (Γ.addLive α) (Γ_b.addLive α) f τs τ allowDead := by
  -- PN-TODO(Pin.addLive): spec § 6 PS-8 (`Reorg-FreshLifetime`: `Γ`-facts are kept and the
  -- protection is untouched, the new lifetime occurring in no pin). The `+` derivation of the
  -- pin is moved to `Γ ∪ {α}` (the opening names `β⃗` re-chosen away from `α`); `Γ ≤ Γ ∪ {α}`
  -- does not hold, so `Pin.mono` does not apply. RC-10: the protection context `Γ_b` gets `α`
  -- too (`Γ_b ∪ {α}`; `α` fresh for `Γ_b`).
  sorry

theorem Pin.addLive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {f : String}
    {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool} {α : BC.Lifetime}
    (hfresh : Γ.toLftCtx.fresh α) (hατs : ∀ τ_j ∈ τs, α ∉ τ_j.lifetimes)
    (hατ : α ∉ τ.lifetimes)
    (h : Pin D Δ Γ f τs τ allowDead) : Pin D Δ (Γ.addLive α) f τs τ allowDead :=
  PinProt.addLive hfresh hfresh hατs hατ h

end BorrowCheck.LLBCA

end
